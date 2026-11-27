// png-squeeze-01: a lossless PNG re-encoder.
//
// Strategy (all deterministic, no clock, no randomness):
//   1. Decode the stored RGBA input PNG.
//   2. Analyse the pixels: opaque? grey? at most 256 distinct colours?
//      a single fully-transparent value usable as a tRNS key?
//   3. Screen candidate forms the way a scale compressor would, then
//      keep the smallest by real zlib bytes:
//        - palette (colour type 3) when <= 256 colours: orders by count,
//          by first occurrence, and by luminance; filters None, minsum,
//          and per-row brute force (each row's five filters weighed by a
//          real level-4 deflate after the previous 32 KiB of stream);
//        - channel forms: grey (0), grey+alpha (4), RGB (2), RGBA (6),
//          with a tRNS key when the image has one transparent value;
//          filters fixed 0..4, minsum, fewest-distinct-pairs, brute.
//   4. Re-compress the winner's filtered bytes with an optimal-parsing
//      deflate (./deflate.ts, zopfli-style) and with several level-9
//      zlib settings and keep the smallest stream.
//   5. Write exactly IHDR, PLTE (palette only), tRNS, IDAT, IEND.
//
// Only Node built-ins are used. The program reads MAKEFUN_INPUT_DIR
// (default /input) and writes MAKEFUN_OUTPUT_DIR (default /output).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';
import { deflateOptimal } from './deflate.ts';

// ---------------------------------------------------------------- PNG bits

const SIG = [137, 80, 78, 71, 13, 10, 26, 10];

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) !== 0 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start = 0, end = bytes.length) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function pngOf(chunks) {
  let size = SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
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

// ---------------------------------------------------------------- filtering

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Row `cur` (stride samples, bpp bytes a pixel, `prev` the row above or
// null) filtered by `type` into out[0, stride).
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

// The sum of a filtered row's bytes read as signed values, absolute.
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// How many distinct neighbouring byte pairs a filtered row holds.
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

// Undo the five PNG filters of `raw` (height rows of a filter byte plus
// width * bpp samples) into plain samples.
function unfilter(raw, width, height, bpp) {
  const stride = width * bpp;
  const out = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) {
      out.set(raw.subarray(src, src + stride), o);
    } else if (ft === 1) {
      for (let i = 0; i < stride; i++) out[o + i] = raw[src + i] + (i >= bpp ? out[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) out[o + i] = raw[src + i] + (y > 0 ? out[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) out[o + i] = raw[src + i] + (((i >= bpp ? out[o + i - bpp] : 0) + (y > 0 ? out[p + i] : 0)) >> 1);
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? out[o + i - bpp] : 0;
        const b = y > 0 ? out[p + i] : 0;
        const c = y > 0 && i >= bpp ? out[p + i - bpp] : 0;
        out[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else {
      throw new Error(`row ${y} has filter type ${ft}`);
    }
  }
  return out;
}

// Decode an input PNG (any of colour types 0, 2, 3, 4, 6 at bit depth 8)
// into RGBA bytes. The contest's inputs are stored type 6, unfiltered.
function decodeInput(bytes) {
  for (let i = 0; i < 8; i++) if (bytes[i] !== SIG[i]) throw new Error('not a PNG');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let width = 0;
  let height = 0;
  let colourType = 6;
  let palette = null;
  let trns = null;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      width = dv.getUint32(0);
      height = dv.getUint32(4);
      colourType = data[9];
    } else if (type === 'PLTE') {
      palette = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
    at += 12 + len;
  }
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const bpp = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[colourType];
  if (bpp === undefined) throw new Error(`unsupported colour type ${colourType}`);
  const samples = unfilter(raw, width, height, bpp);
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) {
    rgba.set(samples);
  } else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = palette[e * 3];
      rgba[d + 1] = palette[e * 3 + 1];
      rgba[d + 2] = palette[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
  }
  return { rgba, width, height };
}

// ---------------------------------------------------------------- analysis

// One pixel's 32-bit key, built from its bytes (never from a word view,
// so the result does not depend on the platform's byte order).
function keyOf(rgba, d) {
  return rgba[d] | (rgba[d + 1] << 8) | (rgba[d + 2] << 16) | (rgba[d + 3] << 24);
}

// Whether every pixel is opaque, whether every pixel is grey, and the
// distinct colours with their counts and first-seen order (null when
// there are more than 256).
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  const first = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = keyOf(rgba, d);
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) {
          many = true;
        } else {
          counts.set(c, 1);
          first.set(c, i);
        }
      } else {
        counts.set(c, k + 1);
      }
    }
  }
  if (many) return { opaque, grey, colours: null };
  const colours = [...counts.keys()].map((c) => ({
    rgba: [c & 0xff, (c >> 8) & 0xff, (c >> 16) & 0xff, (c >> 24) & 0xff],
    word: c,
    count: counts.get(c),
    first: first.get(c),
  }));
  return { opaque, grey, colours };
}

// The one fully transparent value (grey sample, or RGB triple packed as
// r<<16|g<<8|b) the image may key by tRNS instead of an alpha channel:
// every non-opaque pixel is that exact value at alpha 0, and no opaque
// pixel holds that value. Null when there is none.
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

// The image's samples in colour type `ct` (0, 2, 4 or 6) from its RGBA.
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// ---------------------------------------------------------------- palette

// A palette's entries in trial order: transparent entries first (by
// alpha), then by `order` ('count' | 'first' | 'luminance').
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    if (order === 'first') return x.first - y.first;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) indices[i] = index.get(keyOf(rgba, d));
  return { plte, trns, indices };
}

// ---------------------------------------------------------------- screening

const BRUTE_CONTEXT = 32768;
const SCREEN = Object.freeze({ level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY });
const BRUTE = Object.freeze({ level: 4, memLevel: 9 });

// The filtered data of `samples` (height rows of width * bpp samples) by
// `choice`: one fixed filter type for every row, or 'minsum', 'pairs' or
// 'brute' (each row its own filter; the lower type on a tie). `reuse` is
// a scratch buffer of the same size, overwritten and returned.
function filteredData(samples, width, height, bpp, choice, reuse) {
  const stride = width * bpp;
  const size = height * (stride + 1);
  const raw = reuse !== null && reuse !== undefined && reuse.length === size ? reuse : new Uint8Array(size);
  const trial = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        const opts = before.length === 0 ? BRUTE : { level: 4, memLevel: 9, dictionary: before };
        cost = deflateSync(trial[t], opts).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// Bytes a form's PLTE and tRNS chunks take in the file (12 bytes of
// length, type and CRC around each chunk's data).
function chunkBytes(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

// Screen every candidate form/filter choice at level 6 and keep the
// smallest by real zlib bytes plus chunk overhead. The first on a tie.
function screen(rgba, width, height) {
  const { opaque, grey, colours } = analyse(rgba);
  let best = null;
  let spare = null;
  const consider = (form, choice) => {
    const data = filteredData(form.samples, width, height, form.bpp, choice, spare);
    spare = null;
    const zlib = deflateSync(data, SCREEN);
    const bytes = zlib.length + chunkBytes(form);
    if (best === null || bytes < best.bytes) {
      if (best !== null) spare = best.data;
      best = { form, data, zlib, bytes };
    } else {
      spare = data;
    }
  };

  if (colours !== null) {
    for (const [order, filters] of [
      ['count', [0]],
      ['first', [0]],
      ['luminance', [0, 'minsum', 'brute']],
    ]) {
      const p = paletteForm(rgba, colours, order);
      const form = { colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns };
      for (const choice of filters) consider(form, choice);
    }
    if (!grey) return best;
  }

  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  const form = { colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns };
  for (const choice of [0, 1, 2, 3, 4, 'minsum', 'pairs', 'brute']) consider(form, choice);
  return best;
}

// ---------------------------------------------------------------- encoding

// Final zlib settings tried on the winning filtered data; the smallest
// stream wins (the level-6 screening stream and the optimal-parsing
// stream are candidates too). Kept to three level-9 variants: the
// optimal-parsing stream beats every zlib variant on the practice set
// by a wide margin, so these are only a safety net, and each extra
// variant costs a full level-9 pass over the data.
const FINAL = Object.freeze([
  { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY },
  { level: 9, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY },
  { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
]);

function encodePng(rgba, width, height) {
  const { form, data, zlib } = screen(rgba, width, height);
  let idat = zlib;
  // The filtered rows are width * bpp + 1 bytes apart, so the same
  // position in the previous rows is the match distance most worth
  // checking directly (see deflateOptimal).
  const stride = width * form.bpp + 1;
  const opt = deflateOptimal(data, [stride, 2 * stride, 3 * stride]);
  if (opt.length < idat.length) idat = opt;
  for (const opts of FINAL) {
    const z = deflateSync(data, opts);
    if (z.length < idat.length) idat = z;
  }
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------- main

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const bytes = new Uint8Array(readFileSync(join(I, id, 'image.png')));
  const { rgba, width, height } = decodeInput(bytes);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encodePng(rgba, width, height));
}
