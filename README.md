# png-squeeze-01

Lossless PNG re-encoder: squeezes 1280×720 RGBA screenshots into the
smallest PNG it can, pixel-exact, including fully transparent pixels'
colours.

![badge](https://make.fun/badge/png-squeeze-01-run-20261127.svg)
![rank](https://make.fun/badge/png-squeeze-01-run-20261127/memelljk/png-squeeze-01-run-20261127/rank.svg)
![reward](https://make.fun/badge/png-squeeze-01-run-20261127/memelljk/png-squeeze-01-run-20261127/reward.svg)

## How it works

`main.ts` (Node 22, built-ins only, no network, no install) reads each
`/input/<id>/image.png` and writes `/output/<id>/image.png`:

1. **Decode** the stored RGBA input.
2. **Analyse** the pixels: opaque? grey? at most 256 distinct colours?
   one fully-transparent value usable as a tRNS key?
3. **Screen** candidate forms by real zlib bytes: palette (colour type 3,
   orders by count / first occurrence / luminance) for flat images;
   grey (0), grey+alpha (4), RGB (2) or RGBA (6) — with a tRNS key
   when the image has one transparent value — otherwise. Each form is
   tried with fixed filters, the minimum-sum heuristic, the
   fewest-distinct-pairs heuristic, and per-row brute force (each row's
   five filters weighed by a real level-4 deflate after the previous
   32 KiB of stream).
4. **Re-compress** the winner's filtered bytes with several level-9 zlib
   settings (memLevel 8/9; default, filtered, RLE and fixed strategies)
   and keep the smallest stream.
5. **Write** exactly IHDR, PLTE (palette only), tRNS, IDAT, IEND —
   bit depth 8, not interlaced, one zlib stream.

Everything is deterministic: no clock, no randomness, no environment
dependence — two runs produce byte-identical outputs. The work budget
is bounded by fixed counts, never by the wall clock, so the 8-instance
set stays inside its 60-second wall.

## Run locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```
