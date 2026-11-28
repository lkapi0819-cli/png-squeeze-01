// Optimal-parsing DEFLATE encoder (zlib format), written for this entry.
// A shortest-path dynamic program over LZ77 tokens: match ranges for every
// position are found once with hash chains (candidates in increasing
// distance order, so the first distance covering a length is its cheapest),
// cached, and reused by two DP passes whose cost model is a length-limited
// Huffman code built from the previous pass's token frequencies. Blocks are
// emitted with dynamic or fixed Huffman codes, whichever is smaller.
// Deterministic: a pure function of the input bytes.
import { inflateSync } from 'node:zlib';

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_SYM = new Int16Array(259);
for (let s = 0; s < 29; s++) for (let l = LEN_BASE[s]; l < LEN_BASE[s] + (1 << LEN_EXTRA[s]) && l <= 258; l++) LEN_SYM[l] = s;
LEN_SYM[258] = 28;
const DIST_SYM = new Int16Array(32769);
for (let s = 0; s < 30; s++) for (let d = DIST_BASE[s]; d < DIST_BASE[s] + (1 << DIST_EXTRA[s]) && d <= 32768; d++) DIST_SYM[d] = s;

// ---------- length-limited Huffman codes (boundary package-merge) ----------
function codeLengths(freq, maxBits) {
  const n = freq.length;
  const lengths = new Int32Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) { lengths[syms[0]] = 1; return lengths; }
  syms.sort((a, b) => freq[a] - freq[b]);
  const leaves = syms.map((s) => ({ w: freq[s], sym: s, left: null, right: null }));
  let current = leaves;
  for (let level = 1; level < maxBits; level++) {
    const packages = [];
    for (let i = 0; i + 1 < current.length; i += 2) {
      packages.push({ w: current[i].w + current[i + 1].w, sym: -1, left: current[i], right: current[i + 1] });
    }
    const merged = [];
    let a = 0, b = 0;
    while (a < leaves.length || b < packages.length) {
      if (b >= packages.length || (a < leaves.length && leaves[a].w <= packages[b].w)) merged.push(leaves[a++]);
      else merged.push(packages[b++]);
    }
    current = merged;
  }
  const take = current.slice(0, 2 * syms.length - 2);
  const count = (node) => {
    if (node.sym !== -1) { lengths[node.sym]++; return; }
    count(node.left); count(node.right);
  };
  for (const node of take) count(node);
  return lengths;
}

function canonicalCodes(lengths) {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Int32Array(maxLen + 1);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) {
    code = (code + blCount[b - 1]) << 1;
    nextCode[b] = code;
  }
  const codes = new Int32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) if (lengths[i] > 0) codes[i] = nextCode[lengths[i]]++;
  return codes;
}

// ---------- LZ matching ----------
const HASH_BITS = 16;
const HASH_SIZE = 1 << HASH_BITS;
function hash3(data, i) {
  return ((data[i] << 16) ^ (data[i + 1] << 8) ^ data[i + 2]) * 0x9E3779B1 >>> (32 - HASH_BITS);
}
function matchLen(data, a, b, maxL) {
  let l = 0;
  while (l + 8 <= maxL) {
    if (data[a + l] !== data[b + l] || data[a + l + 1] !== data[b + l + 1] || data[a + l + 2] !== data[b + l + 2] || data[a + l + 3] !== data[b + l + 3] ||
        data[a + l + 4] !== data[b + l + 4] || data[a + l + 5] !== data[b + l + 5] || data[a + l + 6] !== data[b + l + 6] || data[a + l + 7] !== data[b + l + 7]) break;
    l += 8;
  }
  while (l < maxL && data[a + l] === data[b + l]) l++;
  return l;
}

class Matcher {
  constructor(data) {
    this.data = data;
    this.head = new Int32Array(HASH_SIZE).fill(-1);
    this.prev = new Int32Array(data.length).fill(-1);
    this.inserted = 0;
    this.subRanges = [];
  }
  insertUpTo(pos) {
    const { data, head, prev } = this;
    while (this.inserted < pos) {
      const i = this.inserted++;
      if (i + 3 <= data.length) {
        const h = hash3(data, i);
        prev[i] = head[h];
        head[h] = i;
      }
    }
  }
  // Fill this.subRanges with [maxLen, dist] ranges: every length in
  // (prevMaxLen, maxLen] first becomes reachable at dist. Returns the
  // longest match length (0 if none).
  longest(pos, maxTries) {
    const { data, head, prev } = this;
    this.insertUpTo(pos);
    const ranges = this.subRanges;
    ranges.length = 0;
    if (pos + 3 > data.length) return 0;
    const maxL = Math.min(258, data.length - pos);
    let cand = head[hash3(data, pos)];
    let covered = 2;
    let tries = maxTries;
    while (cand >= 0 && tries > 0) {
      tries--;
      const dist = pos - cand;
      if (dist > 32768) break;
      if (covered < maxL && data[cand + covered] !== data[pos + covered]) { cand = prev[cand]; continue; }
      const l = matchLen(data, cand, pos, maxL);
      if (l > covered) {
        ranges.push([l, dist]);
        covered = l;
        if (l >= maxL) break;
      }
      cand = prev[cand];
    }
    return covered >= 3 ? covered : 0;
  }
}

// Match ranges for every position, computed once and reused by every parse.
// Ranges are stored in a growable Int32Array (never a plain JS array, whose
// boxed numbers would multiply the memory footprint several times over).
function buildMatchCache(data, chain) {
  const m = new Matcher(data);
  const n = data.length;
  const off = new Int32Array(n + 1);
  let cap = 1 << 20;
  let buf = new Int32Array(cap);
  let len = 0;
  for (let i = 0; i < n; i++) {
    m.longest(i, chain);
    off[i] = len;
    for (const [l, d] of m.subRanges) {
      if (len + 2 > cap) {
        cap *= 2;
        const next = new Int32Array(cap);
        next.set(buf);
        buf = next;
      }
      buf[len++] = l;
      buf[len++] = d;
    }
  }
  off[n] = len;
  return { off, flat: buf.slice(0, len) };
}
// Greedy parse, used only to seed the first frequency model.
function greedyTokens(data, cache) {
  const { off, flat } = cache;
  const tokens = [];
  let i = 0;
  while (i < data.length) {
    if (off[i + 1] > off[i]) {
      tokens.push([flat[off[i + 1] - 2], flat[off[i + 1] - 1]]);
      i += flat[off[i + 1] - 2];
    } else {
      tokens.push([data[i], 0]);
      i += 1;
    }
  }
  return tokens;
}

function freqOf(tokens) {
  const lf = new Int32Array(288);
  const df = new Int32Array(32);
  for (const [a, b] of tokens) {
    if (b === 0) lf[a]++;
    else { lf[257 + LEN_SYM[a]]++; df[DIST_SYM[b]]++; }
  }
  lf[256]++;
  return { lf, df };
}

// Shortest-path DP parse under a Huffman cost model (integer bits).
function dpTokens(data, litLen, distLen, cache) {
  const n = data.length;
  const INF = 0x3fffffff;
  const dp = new Int32Array(n + 1).fill(INF);
  const par = new Int32Array(n + 1).fill(-1);
  const tokLen = new Int32Array(n + 1);
  const tokDist = new Int32Array(n + 1);
  dp[0] = 0;
  const litCost = new Int32Array(256);
  for (let i = 0; i < 256; i++) litCost[i] = litLen[i] > 0 ? litLen[i] : 60;
  const lenCost = new Int32Array(259);
  for (let l = 3; l <= 258; l++) {
    const s = LEN_SYM[l];
    lenCost[l] = (litLen[257 + s] > 0 ? litLen[257 + s] : 60) + LEN_EXTRA[s];
  }
  const distCost = new Int32Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const s = DIST_SYM[d];
    distCost[d] = (distLen[s] > 0 ? distLen[s] : 60) + DIST_EXTRA[s];
  }
  for (let i = 0; i < n; i++) {
    const base = dp[i];
    if (base === INF) continue;
    const lc = base + litCost[data[i]];
    if (lc < dp[i + 1]) { dp[i + 1] = lc; par[i + 1] = i; tokLen[i + 1] = 0; }
    if (i + 3 <= n) {
      const { off, flat } = cache;
      let prevL = 2;
      for (let k = off[i]; k < off[i + 1]; k += 2) {
        const l = flat[k], d = flat[k + 1];
        const dc = distCost[d];
        const lo = Math.max(3, prevL + 1);
        if (lo <= l) {
          const c = base + lenCost[lo] + dc;
          if (c < dp[i + lo]) { dp[i + lo] = c; par[i + lo] = i; tokLen[i + lo] = lo; tokDist[i + lo] = d; }
        }
        for (let s = 0; s < 29; s++) {
          const b = LEN_BASE[s];
          if (b > prevL && b < l) {
            const c = base + lenCost[b] + dc;
            if (c < dp[i + b]) { dp[i + b] = c; par[i + b] = i; tokLen[i + b] = b; tokDist[i + b] = d; }
            const b1 = b - 1;
            if (b1 >= 3 && b1 > prevL) {
              const c1 = base + lenCost[b1] + dc;
              if (c1 < dp[i + b1]) { dp[i + b1] = c1; par[i + b1] = i; tokLen[i + b1] = b1; tokDist[i + b1] = d; }
            }
          }
        }
        const c = base + lenCost[l] + dc;
        if (c < dp[i + l]) { dp[i + l] = c; par[i + l] = i; tokLen[i + l] = l; tokDist[i + l] = d; }
        prevL = l;
      }
    }
  }
  const tokens = [];
  let j = n;
  while (j > 0) {
    const i = par[j];
    if (i < 0) throw new Error('broken DP chain');
    if (tokLen[j] === 0) tokens.push([data[i], 0]);
    else tokens.push([tokLen[j], tokDist[j]]);
    j = i;
  }
  tokens.reverse();
  return tokens;
}

// ---------- bit-level output ----------
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  bits(value, count) {
    this.acc |= value << this.nbits;
    this.nbits += count;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 255);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  align() {
    if (this.nbits > 0) { this.bytes.push(this.acc & 255); this.acc = 0; this.nbits = 0; }
  }
  finish() { this.align(); return Uint8Array.from(this.bytes); }
}

function revBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function fixedLengths() {
  const ll = new Int32Array(288);
  for (let i = 0; i < 144; i++) ll[i] = 8;
  for (let i = 144; i < 256; i++) ll[i] = 9;
  for (let i = 256; i < 280; i++) ll[i] = 7;
  for (let i = 280; i < 288; i++) ll[i] = 8;
  return { ll, dl: new Int32Array(32).fill(5) };
}

function emitBlock(w, tokens, litLengths, distLengths, mode) {
  let ll = litLengths, dl = distLengths;
  if (mode === 'fixed') ({ ll, dl } = fixedLengths());
  const llCodes = canonicalCodes(ll);
  const dlCodes = canonicalCodes(dl);
  w.bits(1, 1); // final block
  if (mode === 'dynamic') {
    w.bits(2, 2);
    let hlit = 287;
    while (hlit > 257 && ll[hlit - 1] === 0) hlit--;
    let hdist = 31;
    while (hdist > 1 && dl[hdist - 1] === 0) hdist--;
    const seq = [];
    const all = [...ll.slice(0, hlit), ...dl.slice(0, hdist)];
    let i = 0;
    while (i < all.length) {
      const v = all[i];
      let run = 1;
      while (i + run < all.length && all[i + run] === v) run++;
      i += run;
      if (v === 0) {
        let r = run;
        while (r >= 11) { const take = Math.min(r, 138); seq.push([18, take]); r -= take; }
        while (r >= 3) { const take = Math.min(r, 10); seq.push([17, take]); r -= take; }
        while (r > 0) { seq.push([0, 1]); r--; }
      } else {
        seq.push([v, 1]);
        let r = run - 1;
        while (r >= 3) { const take = Math.min(r, 6); seq.push([16, take]); r -= take; }
        while (r > 0) { seq.push([v, 1]); r--; }
      }
    }
    const clf = new Int32Array(19);
    for (const [s] of seq) clf[s]++;
    const clLengths = codeLengths(clf, 7);
    const clCodes = canonicalCodes(clLengths);
    let hclen = 19;
    while (hclen > 4 && clLengths[CL_ORDER[hclen - 1]] === 0) hclen--;
    w.bits(hlit - 257, 5);
    w.bits(hdist - 1, 5);
    w.bits(hclen - 4, 4);
    for (let k = 0; k < hclen; k++) w.bits(clLengths[CL_ORDER[k]], 3);
    for (const [s, cnt] of seq) {
      w.bits(revBits(clCodes[s], clLengths[s]), clLengths[s]);
      if (s === 16) w.bits(cnt - 3, 2);
      else if (s === 17) w.bits(cnt - 3, 3);
      else if (s === 18) w.bits(cnt - 11, 7);
    }
  } else {
    w.bits(1, 2);
  }
  for (const [a, b] of tokens) {
    if (b === 0) {
      w.bits(revBits(llCodes[a], ll[a]), ll[a]);
    } else {
      const ls = LEN_SYM[a];
      w.bits(revBits(llCodes[257 + ls], ll[257 + ls]), ll[257 + ls]);
      if (LEN_EXTRA[ls] > 0) w.bits(a - LEN_BASE[ls], LEN_EXTRA[ls]);
      const ds = DIST_SYM[b];
      w.bits(revBits(dlCodes[ds], dl[ds]), dl[ds]);
      if (DIST_EXTRA[ds] > 0) w.bits(b - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.bits(revBits(llCodes[256], ll[256]), ll[256]);
}

function blockBitSize(tokens, ll, dl) {
  let bits = 3;
  for (const [a, b] of tokens) {
    if (b === 0) bits += ll[a];
    else bits += ll[257 + LEN_SYM[a]] + LEN_EXTRA[LEN_SYM[a]] + dl[DIST_SYM[b]] + DIST_EXTRA[DIST_SYM[b]];
  }
  return bits + ll[256];
}

function modelFrom(tokens) {
  const { lf, df } = freqOf(tokens);
  const ll = codeLengths(lf, 15);
  let dl = codeLengths(df, 15);
  if (dl.every((x) => x === 0)) { dl = new Int32Array(32); dl[0] = 1; }
  return { ll, dl };
}

// Compress data into a zlib stream with the optimal parser.
// chain: hash-chain walk budget per position.
export function optDeflate(data, chain = 640) {
  const cache = buildMatchCache(data, chain);
  let { ll, dl } = modelFrom(greedyTokens(data, cache));
  let tokens = dpTokens(data, ll, dl, cache);
  ({ ll, dl } = modelFrom(tokens));
  const tokens2 = dpTokens(data, ll, dl, cache);
  ({ ll, dl } = modelFrom(tokens2));
  const dynBits = blockBitSize(tokens2, ll, dl);
  const { ll: fll, dl: fdl } = fixedLengths();
  const fixBits = blockBitSize(tokens2, fll, fdl);
  const w = new BitWriter();
  emitBlock(w, tokens2, ll, dl, dynBits <= fixBits ? 'dynamic' : 'fixed');
  const body = w.finish();
  const out = new Uint8Array(body.length + 6);
  out[0] = 0x78; out[1] = 0xda;
  out.set(body, 2);
  let a = 1, b = 0;
  for (let i = 0; i < data.length;) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) { a += data[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  const adler = ((b << 16) | a) >>> 0;
  out[out.length - 4] = (adler >>> 24) & 255;
  out[out.length - 3] = (adler >>> 16) & 255;
  out[out.length - 2] = (adler >>> 8) & 255;
  out[out.length - 1] = adler & 255;
  // Safety: never ship a stream that does not round-trip.
  const back = inflateSync(out);
  if (back.length !== data.length) throw new Error('optDeflate round-trip failed');
  for (let i = 0; i < data.length; i++) if (back[i] !== data[i]) throw new Error('optDeflate round-trip mismatch');
  return out;
}
