# png-squeeze-01 — smallest lossless PNG

[![make.fun bounty](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/lkapi0819-cli/png-squeeze-01/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/lkapi0819-cli/png-squeeze-01/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127)

A program (`main.ts`, Node 22, no dependencies) that recompresses each
1280×720 RGBA screenshot in `/input/<id>/image.png` into the smallest
lossless PNG it can build, written to `/output/<id>/image.png`. Every pixel
— including the colour of fully transparent pixels — decodes exactly.

How it squeezes:

- **Colour-type reduction**: palette (type 3) when the image holds at most
  256 colours, grey (0) or grey+alpha (4) for grey images, RGB (2) when
  opaque, and a tRNS key instead of an alpha channel when exactly one fully
  transparent value is used.
- **Palette orders**: transparent entries first (short tRNS), then by count,
  luminance, or RGB value; each order is deflated and the smallest kept.
- **Filtering**: every row is tried under all five PNG filters and the
  per-row winner is picked by MSAD (sum of absolute signed filtered bytes);
  fixed Paeth and fixed Up streams compete against the adaptive stream.
- **Deflate**: zlib level 9 under the default and filtered strategies.
  For filtered streams up to ~1.2 MB, a purpose-built optimal-parsing
  encoder (`deflate.ts`: hash-chain match ranges cached per position,
  a shortest-path DP over LZ77 tokens under a Huffman cost model,
  length-limited package-merge Huffman codes, two model iterations)
  usually beats zlib by several percent more; the smaller stream wins.
  All choices depend only on the input bytes, so two runs write
  identical output.

Run locally:

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
