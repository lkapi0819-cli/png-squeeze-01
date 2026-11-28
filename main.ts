// png-squeeze-01: lossless PNG recompressor.
// Reads each /input/<id>/image.png (1280x720 RGBA, stored) and writes the same
// image as the smallest PNG we can build in the time budget: colour-type
// reduction (palette / grey / grey+alpha / RGB / tRNS keying), several palette
// orders, per-row filtering (all five fixed filters plus MSAD-adaptive and
// fewest-distinct-pairs-adaptive streams, screened by a level-6 deflate), and
// zlib level 9 under multiple strategies, keeping the smallest valid file.
// Deterministic: every choice depends only on the input bytes and fixed work,
// never on the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';
import { optDeflate } from './deflate.ts';

// ---------- PNG primitives ----------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---------- decoder (input is colour type 6, but handle the general case) ----------
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let width = 0, height = 0, colourType = 6;
  let palette = null, trns = null;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      width = view.getUint32(at + 8);
      height = view.getUint32(at + 12);
      colourType = data[9];
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
    at += 12 + len;
  }
  let rawLen = 0;
  for (const d of idat) rawLen += d.length;
  const zdata = new Uint8Array(rawLen);
  let off = 0;
  for (const d of idat) { zdata.set(d, off); off += d.length; }
  const raw = inflateSync(zdata);
  const ch = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colourType];
  const stride = width * ch;
  const rgba = new Uint8Array(width * height * 4);
  let prev = null;
  for (let y = 0; y < height; y++) {
    const rowAt = y * (stride + 1);
    const f = raw[rowAt];
    const row = raw.subarray(rowAt + 1, rowAt + 1 + stride);
    const recon = new Uint8Array(stride);
    for (let i = 0; i < stride; i++) {
      const a = i >= ch ? recon[i - ch] : 0;
      const b = prev ? prev[i] : 0;
      const c = prev && i >= ch ? prev[i - ch] : 0;
      let v = row[i];
      if (f === 1) v = (v + a) & 255;
      else if (f === 2) v = (v + b) & 255;
      else if (f === 3) v = (v + ((a + b) >> 1)) & 255;
      else if (f === 4) v = (v + paeth(a, b, c)) & 255;
      recon[i] = v;
    }
    const out = y * width * 4;
    if (colourType === 6) rgba.set(recon, out);
    else if (colourType === 2) {
      for (let x = 0, s = 0; x < width; x++, s += 3) {
        const d = out + x * 4;
        rgba[d] = recon[s]; rgba[d + 1] = recon[s + 1]; rgba[d + 2] = recon[s + 2]; rgba[d + 3] = 255;
        if (trns && recon[s] === ((trns[0] << 8) | trns[1]) && recon[s + 1] === ((trns[2] << 8) | trns[3]) && recon[s + 2] === ((trns[4] << 8) | trns[5])) rgba[d + 3] = 0;
      }
    } else if (colourType === 0) {
      for (let x = 0; x < width; x++) {
        const d = out + x * 4;
        rgba[d] = rgba[d + 1] = rgba[d + 2] = recon[x];
        rgba[d + 3] = trns && recon[x] === ((trns[0] << 8) | trns[1]) ? 0 : 255;
      }
    } else if (colourType === 4) {
      for (let x = 0, s = 0; x < width; x++, s += 2) {
        const d = out + x * 4;
        rgba[d] = rgba[d + 1] = rgba[d + 2] = recon[s];
        rgba[d + 3] = recon[s + 1];
      }
    } else if (colourType === 3) {
      for (let x = 0; x < width; x++) {
        const d = out + x * 4;
        const idx = recon[x];
        rgba[d] = palette[idx * 3]; rgba[d + 1] = palette[idx * 3 + 1]; rgba[d + 2] = palette[idx * 3 + 2];
        rgba[d + 3] = trns && idx < trns.length ? trns[idx] : 255;
      }
    }
    prev = recon;
  }
  return { rgba, width, height };
}

// ---------- analysis ----------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.entries()].map(([c, count]) => ({
    rgba: [(c >>> 24) & 255, (c >>> 16) & 255, (c >>> 8) & 255, c & 255],
    key: c, count,
  }));
  return { opaque, grey, colours };
}

function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// ---------- filtering ----------
// Distinct-pair tracking for the "pairs" heuristic, which favours rows whose
// byte bigrams a dictionary coder can reuse.
const pairSeen = new Int32Array(65536);
let pairStamp = 0;

// Filter one row with filter t into out, returning [msad, pairs]: the MSAD
// cost (sum of the absolute signed filtered bytes) and the number of
// distinct adjacent byte pairs, both computed in the same pass. MSAD tracks
// the entropy of the filtered row closely on screenshots, and both are cheap
// enough to run for all five filters on every row.
function filterRow(t, cur, prev, bpp, out) {
  const n = cur.length;
  let msad = 0;
  let pairs = 0;
  const stamp = ++pairStamp;
  if (t === 0) out.set(cur);
  for (let i = 0; i < n; i++) {
    let v;
    if (t === 0) v = cur[i];
    else if (t === 1) v = (cur[i] - (i >= bpp ? cur[i - bpp] : 0)) & 255;
    else if (t === 2) v = (cur[i] - (prev ? prev[i] : 0)) & 255;
    else if (t === 3) v = (cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev ? prev[i] : 0)) >> 1)) & 255;
    else {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev ? prev[i] : 0;
      const c = prev && i >= bpp ? prev[i - bpp] : 0;
      v = (cur[i] - paeth(a, b, c)) & 255;
    }
    out[i] = v;
    msad += v < 128 ? v : 256 - v;
    if (i > 0) {
      const p = (out[i - 1] << 8) | v;
      if (pairSeen[p] !== stamp) { pairSeen[p] = stamp; pairs++; }
    }
  }
  return [msad, pairs];
}

// Build every candidate filtered stream for one form in a single pass:
// the five fixed filters, the MSAD-adaptive stream and the pairs-adaptive
// stream. Returns [{data}] (filter choice is implicit in each stream).
function candidateStreams(samples, width, height, bpp) {
  const stride = width * bpp;
  const rowBytes = stride + 1;
  const mk = () => new Uint8Array(height * rowBytes);
  const fixed = [mk(), mk(), mk(), mk(), mk()];
  const msadStream = mk();
  const pairsStream = mk();
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride));
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * rowBytes;
    let bestMsad = Infinity, tMsad = 0;
    let bestPairs = Infinity, tPairs = 0;
    for (let t = 0; t < 5; t++) {
      const [cost, pc] = filterRow(t, cur, prev, bpp, trials[t]);
      fixed[t][at] = t;
      fixed[t].set(trials[t], at + 1);
      if (cost < bestMsad) { bestMsad = cost; tMsad = t; }
      if (pc < bestPairs) { bestPairs = pc; tPairs = t; }
    }
    msadStream[at] = tMsad;
    msadStream.set(trials[tMsad], at + 1);
    pairsStream[at] = tPairs;
    pairsStream.set(trials[tPairs], at + 1);
  }
  return [...fixed, msadStream, pairsStream];
}

// ---------- palette forms ----------
function paletteForm(rgba, colours, order) {
  const entries = [...colours];
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  entries.sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.key - y.key;
    if (order === 'rgb') return x.key - y.key;
    return y.count - x.count || x.key - y.key;
  });
  const index = new Map(entries.map((c, i) => [c.key, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  let lastKey = -1, lastIdx = 0;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const key = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
    if (key === lastKey) { indices[i] = lastIdx; continue; }
    lastKey = key;
    lastIdx = index.get(key);
    indices[i] = lastIdx;
  }
  return { plte, trns, indices };
}

// ---------- candidate evaluation ----------
// Screen every stream with a level-6 deflate (cheap, ranks candidates well),
// then re-deflate the best two at level 9 under both strategies.
const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };
const FINAL_OPTS = [
  { level: 9, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY },
  { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
  { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY },
];

function tryForm(width, height, form, best) {
  const overhead = 8 + 25 + 12 + (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
  const streams = candidateStreams(form.samples, width, height, form.bpp);
  const screened = streams.map((data) => ({ data, len: deflateSync(data, SCREEN).length + overhead }));
  screened.sort((a, b) => a.len - b.len);
  // Drop the losing streams' buffers before the level-9 trials so peak
  // memory stays well inside the sandbox's 512 MB.
  for (let i = 2; i < screened.length; i++) screened[i].data = null;
  for (const [ci, cand] of screened.slice(0, 2).entries()) {
    for (const [oi, opts] of FINAL_OPTS.entries()) {
      if (ci === 1 && oi > 0) break; // second stream: default strategy only
      const z = deflateSync(cand.data, opts);
      const total = overhead + z.length;
      if (best === null || total < best.total) {
        best = { total, form, data: cand.data, z: new Uint8Array(z.buffer, z.byteOffset, z.length) };
      }
    }
  }
  return best;
}

// For streams up to ~1.2 MB the optimal-parsing encoder in deflate.ts
// (hash-chain DP with a Huffman cost model) usually beats zlib level 9 by
// several percent; keep whichever stream is smaller.
function polish(best) {
  if (best.data.length <= 1200000) {
    const z = optDeflate(best.data, 512);
    const overhead = best.total - best.z.length;
    if (overhead + z.length < best.total) {
      return { total: overhead + z.length, form: best.form, data: best.data, z };
    }
  }
  return best;
}

function compress(rgba, width, height) {
  const { opaque, grey, colours } = analyse(rgba);
  let best = null;
  if (colours !== null) {
    for (const order of ['count', 'luminance', 'rgb']) {
      const p = paletteForm(rgba, colours, order);
      const form = { colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns };
      best = tryForm(width, height, form, best);
    }
    if (!grey) return finish(width, height, polish(best));
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, (key >>> 16) & 255, 0, (key >>> 8) & 255, 0, key & 255);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  const form = { colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns };
  best = tryForm(width, height, form, best);
  return finish(width, height, polish(best));
}

function finish(width, height, best) {
  const form = best.form;
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte) chunks.push(['PLTE', form.plte]);
  if (form.trns) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', best.z]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------- main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const bytes = new Uint8Array(readFileSync(join(I, id, 'image.png')));
  const { rgba, width, height } = decodePng(bytes);
  const out = compress(rgba, width, height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), out);
}
