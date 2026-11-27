// Optimal-parsing DEFLATE (zopfli-style), written from first principles.
//
// The encoder parses the input with a shortest-path dynamic program over
// LZ77 tokens (literals and matches of length 3..258, distance <= 32768),
// scored by the true bit cost of the Huffman code in use. It iterates:
// a first parse under the fixed Huffman costs, then re-parses under
// dynamic Huffman codes rebuilt from the previous parse's symbol
// frequencies (length-limited by package-merge, max 15 bits). Each block
// is emitted with dynamic Huffman codes, or with fixed codes when that
// is smaller, or stored when that is smaller. Match candidates come from
// a hash-chain search that keeps, per position, the longest match and
// the most recent match.
//
// Everything here is deterministic: no clock, no randomness, no I/O.
// Only Node built-ins are used (none, in fact, beyond the language).

// ------------------------------------------------------------------ tables

// Length symbols 257..285: base length and extra bits (RFC 1951).
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
// Distance symbols 0..29: base distance and extra bits.
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// Length symbol for every match length 3..258.
const LEN_SYM = new Uint8Array(259);
for (let s = 0; s < 29; s++) {
  const top = Math.min(258, LEN_BASE[s] + (1 << LEN_EXTRA[s]) - 1);
  for (let l = LEN_BASE[s]; l <= top; l++) LEN_SYM[l] = s;
}
// Distance symbol for every distance 1..32768.
const DIST_SYM = new Uint8Array(32769);
for (let s = 0; s < 30; s++) {
  const top = Math.min(32768, DIST_BASE[s] + (1 << DIST_EXTRA[s]) - 1);
  for (let d = DIST_BASE[s]; d <= top; d++) DIST_SYM[d] = s;
}

// For a match of maximum length L, the lengths worth trying in the DP:
// the top of every length-symbol range up to L, plus L itself. Inside
// one symbol's range the bit cost is flat, so the longest length of the
// range dominates the shorter ones at the same distance.
const LEN_TRIALS = [];
for (let L = 3; L <= 258; L++) {
  const t = [];
  for (let s = 0; s < 29; s++) {
    if (LEN_BASE[s] > L) break;
    t.push(Math.min(L, LEN_BASE[s] + (1 << LEN_EXTRA[s]) - 1));
  }
  if (t[t.length - 1] !== L) t.push(L);
  LEN_TRIALS[L] = t;
}

// The order the code-length code's lengths are written in (RFC 1951).
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

// ---------------------------------------------------------------- bit writer

class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(capacity);
    this.pos = 0;
    this.bitbuf = 0;
    this.bitcnt = 0;
  }
  grow() {
    const bigger = new Uint8Array(this.buf.length * 2);
    bigger.set(this.buf.subarray(0, this.pos));
    this.buf = bigger;
  }
  // Write the low `count` bits of `value`, least-significant bit first.
  writeBits(value, count) {
    if (this.pos + 4 >= this.buf.length) this.grow();
    this.bitbuf |= value << this.bitcnt;
    this.bitcnt += count;
    while (this.bitcnt >= 8) {
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf >>>= 8;
      this.bitcnt -= 8;
    }
  }
  // Write one whole byte; only valid on a byte boundary.
  writeByte(value) {
    if (this.pos + 1 >= this.buf.length) this.grow();
    this.buf[this.pos++] = value & 0xff;
  }
  // Pad with zero bits up to the next byte boundary.
  align() {
    if (this.bitcnt > 0) {
      this.buf[this.pos++] = this.bitbuf & 0xff;
      this.bitbuf = 0;
      this.bitcnt = 0;
    }
  }
  // Total bits written so far (flushed bytes plus the pending bits).
  bitLength() {
    return this.pos * 8 + this.bitcnt;
  }
  bytes() {
    return this.buf.subarray(0, this.pos);
  }
}

function adler32(data) {
  const MOD = 65521;
  let a = 1;
  let b = 0;
  for (let i = 0; i < data.length; i++) {
    a += data[i];
    if (a >= MOD) a -= MOD;
    b += a;
    if (b >= MOD) b -= MOD;
  }
  return ((b << 16) | a) >>> 0;
}

// ------------------------------------------------------- Huffman code lengths

// Length-limited Huffman code lengths by the package-merge method:
// repeat (maxBits - 1) rounds of packaging the current list into pairs
// and merging the packages back with the original singletons, keeping
// the smallest 2m - 2 items; a symbol's length is how many items of the
// final list contain it. The result is a complete prefix code with no
// length above maxBits. Symbols with zero frequency get length 0.
function huffmanLengths(freq, maxBits) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  const m = syms.length;
  if (m === 0) return lengths;
  if (m === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  if (m === 2) {
    lengths[syms[0]] = 1;
    lengths[syms[1]] = 1;
    return lengths;
  }
  const singles = syms.map((s) => ({ w: freq[s], members: [s] }));
  singles.sort((a, b) => a.w - b.w || a.members[0] - b.members[0]);
  const keep = 2 * m - 2;
  let cur = singles.slice();
  for (let round = 0; round < maxBits - 1; round++) {
    const sorted = cur.slice().sort((a, b) => a.w - b.w);
    const packaged = [];
    for (let i = 0; i + 1 < sorted.length; i += 2) {
      packaged.push({
        w: sorted[i].w + sorted[i + 1].w,
        members: sorted[i].members.concat(sorted[i + 1].members),
      });
    }
    if (sorted.length % 2 === 1) packaged.push(sorted[sorted.length - 1]);
    const merged = packaged.concat(singles);
    merged.sort((a, b) => a.w - b.w);
    cur = merged.slice(0, keep);
  }
  for (const it of cur) for (const s of it.members) lengths[s]++;
  // Safety net: if anything came out wrong (it should not), fall back
  // to a plain complete code, longest lengths to the rarest symbols.
  let bad = false;
  for (const s of syms) if (lengths[s] === 0 || lengths[s] > maxBits) bad = true;
  if (bad) {
    lengths.fill(0);
    const order = syms.slice().sort((a, b) => freq[b] - freq[a]);
    const d = Math.floor(Math.log2(m));
    const atD = 2 * (1 << d) - m; // symbols at depth d in a complete tree
    for (let i = 0; i < order.length; i++) lengths[order[i]] = i < atD ? d : d + 1;
  }
  return lengths;
}

// Canonical Huffman codes from lengths. Returns the code values and
// their bit-reversed forms (DEFLATE writes a code most-significant bit
// first, while the bit writer emits least-significant bit first).
function canonicalCodes(lengths) {
  const n = lengths.length;
  let maxLen = 0;
  for (let i = 0; i < n; i++) if (lengths[i] > maxLen) maxLen = lengths[i];
  const blCount = new Int32Array(maxLen + 2);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const nextCode = new Int32Array(maxLen + 2);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) {
    code = (code + blCount[b - 1]) << 1;
    nextCode[b] = code;
  }
  const rev = new Int32Array(n);
  for (let s = 0; s < n; s++) {
    const len = lengths[s];
    if (len === 0) continue;
    let c = nextCode[len]++;
    let r = 0;
    for (let k = 0; k < len; k++) {
      r = (r << 1) | (c & 1);
      c >>= 1;
    }
    rev[s] = r;
  }
  return rev;
}

// The fixed Huffman code lengths (RFC 1951) and their reversed codes.
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 288; i++) {
  FIXED_LIT_LEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
}
const FIXED_DIST_LEN = new Uint8Array(32).fill(5);
const FIXED_LIT_REV = canonicalCodes(FIXED_LIT_LEN);
const FIXED_DIST_REV = canonicalCodes(FIXED_DIST_LEN);

// ------------------------------------------------------------ cost tables

// One cost model for the DP: bit cost of every literal/length symbol,
// of every match length, and of every distance.
function costTables(litLen, distLen) {
  const litCost = new Int32Array(288);
  for (let s = 0; s < 288; s++) litCost[s] = litLen[s] === 0 ? 15 : litLen[s];
  const lenCostByLen = new Int32Array(259);
  for (let len = 3; len <= 258; len++) {
    const s = LEN_SYM[len];
    lenCostByLen[len] = (litLen[257 + s] === 0 ? 15 : litLen[257 + s]) + LEN_EXTRA[s];
  }
  const distCostByDist = new Int32Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const s = DIST_SYM[d];
    distCostByDist[d] = (distLen[s] === 0 ? 15 : distLen[s]) + DIST_EXTRA[s];
  }
  return { litCost, lenCostByLen, distCostByDist };
}

const FIXED_TABLES = costTables(FIXED_LIT_LEN, FIXED_DIST_LEN);

// Tuning knobs for the match search and the parse iterations.
const BLOCK_SIZE = 1048576; // bytes of input per deflate block
const DYNAMIC_PASSES = 2; // dynamic-cost DP re-parses after the fixed one
const HASH_BITS = 15;
const HASH_MASK = (1 << HASH_BITS) - 1;
const CHAIN_MAX = 320; // hash-chain steps walked per position searched
const GOOD_LEN = 258; // stop the chain walk once a match this long is found
const HINT_GATE = 258; // try suggested distances whenever the chain's best match is shorter than this (258 = almost always)

// --------------------------------------------------------------- scratch

// Reusable per-block working arrays, grown to the largest block seen.
const scratch = {
  size: 0,
  head3: null,
  head4: null,
  prev4: null,
  lenA: null,
  distA: null,
  lenB: null,
  distB: null,
  costs: null,
  choiceLen: null,
  choiceDist: null,
  tokA: null,
  tokB: null,
  litFreq: null,
  distFreq: null,
};

function ensureScratch(n) {
  if (scratch.size >= n) return;
  scratch.size = n;
  scratch.head3 = new Int32Array(1 << HASH_BITS);
  scratch.head4 = new Int32Array(1 << HASH_BITS);
  scratch.prev4 = new Int32Array(n);
  scratch.lenA = new Uint16Array(n);
  scratch.distA = new Uint16Array(n);
  scratch.lenB = new Uint16Array(n);
  scratch.distB = new Uint16Array(n);
  scratch.costs = new Int32Array(n + 1);
  scratch.choiceLen = new Uint16Array(n + 1);
  scratch.choiceDist = new Uint16Array(n + 1);
  scratch.tokA = new Int32Array(n);
  scratch.tokB = new Int32Array(n);
  scratch.litFreq = new Int32Array(288);
  scratch.distFreq = new Int32Array(32);
}

// ------------------------------------------------------------ match finder

// For every position of the block, find two match candidates: the
// longest match and the most recent match. Candidates are stored in
// the scratch arrays; a zero length means "no candidate". The search
// is cost-model independent, so it runs once per block and every DP
// pass reuses it.
//
// `distances` holds extra distances worth checking directly (a row
// stride, for instance): the hash chain buries a match at such a
// distance under many nearer same-hash positions, so the chain walk
// rarely reaches it, while a direct check is one compare loop. They
// are only tried where the chain's best match is still short, which
// is exactly where they matter.
function findMatches(data, start, n, distances) {
  const head3 = scratch.head3;
  const head4 = scratch.head4;
  const prev4 = scratch.prev4;
  const lenA = scratch.lenA;
  const distA = scratch.distA;
  const lenB = scratch.lenB;
  const distB = scratch.distB;
  const d = data.subarray(start, start + n);
  head3.fill(-1);
  head4.fill(-1);
  for (let i = 0; i < n; i++) {
    lenA[i] = 0;
    lenB[i] = 0;
    distA[i] = 0;
    distB[i] = 0;
    if (i + 3 > n) continue; // too close to the end to start a match
    let bestLen = 2;
    let bestDist = 0;
    let firstLen = 0;
    let firstDist = 0;
    const maxLen = Math.min(258, n - i);
    const minPos = i > 32768 ? i - 32768 : 0;
    // Candidate B: the most recent position with the same 3 bytes.
    // This is the only source of length-3 matches (the 4-byte chain
    // below cannot see them), and it is also the DP's second
    // candidate, the smallest-distance match.
    const h3 = ((d[i] << 10) ^ (d[i + 1] << 5) ^ d[i + 2]) & HASH_MASK;
    const p3 = head3[h3];
    head3[h3] = i;
    if (p3 >= minPos) {
      const dist = i - p3;
      let len = 0;
      while (len < maxLen && d[p3 + len] === d[i + len]) len++;
      if (len >= 3) {
        firstLen = len;
        firstDist = dist;
        bestLen = len;
        bestDist = dist;
      }
    }
    // Candidate A: walk the 4-byte hash chain for the longest match.
    // Four-byte keys repeat far less often than three-byte keys, so
    // the chains are short and the walk is cheap; every match it
    // finds is at least 4 long. A candidate can only beat the current
    // best length if the byte at that offset matches, so the walk
    // skips the full compare for most candidates.
    if (i + 4 <= n) {
      const key =
        (d[i] << 24) | (d[i + 1] << 16) | (d[i + 2] << 8) | d[i + 3];
      // Fibonacci hashing: the multiply spreads the 32-bit key, and
      // the top HASH_BITS bits are the bucket index.
      const h4 = (Math.imul(key, 2654435761) >>> (32 - HASH_BITS)) & HASH_MASK;
      let cand = head4[h4];
      let steps = 0;
      while (bestLen < GOOD_LEN && cand >= minPos && steps < CHAIN_MAX) {
        steps++;
        const dist = i - cand;
        if (bestLen < maxLen && d[cand + bestLen] === d[i + bestLen]) {
          let len = 0;
          while (len < maxLen && d[cand + len] === d[i + len]) len++;
          if (len >= 3 && len > bestLen) {
            bestLen = len;
            bestDist = dist;
            if (len >= GOOD_LEN) break;
          }
        }
        cand = prev4[cand];
      }
      prev4[i] = head4[h4];
      head4[h4] = i;
    }
    if (bestLen < HINT_GATE && distances !== null && distances !== undefined) {
      // The chain's best is short: try the suggested distances. A
      // probe of bestLen + 1 bytes decides whether one beats it, so
      // a miss costs about bestLen compares, not a full match length.
      for (let hi = 0; hi < distances.length; hi++) {
        const dist = distances[hi];
        if (dist <= 0 || dist > i || dist > 32768) continue;
        const base = i - dist;
        const cur = i;
        const probe = Math.min(maxLen, bestLen + 1);
        let len = 0;
        while (len < probe && d[base + len] === d[cur + len]) len++;
        if (len > bestLen) {
          while (len < maxLen && d[base + len] === d[cur + len]) len++;
          bestLen = len;
          bestDist = dist;
        } else if (len === bestLen && len >= 3 && dist < bestDist) {
          bestDist = dist;
        }
      }
    }
    if (bestLen >= 3) {
      lenA[i] = bestLen;
      distA[i] = bestDist;
    }
    if (firstLen >= 3 && !(firstLen === bestLen && firstDist === bestDist)) {
      lenB[i] = firstLen;
      distB[i] = firstDist;
    }
  }
}

// ------------------------------------------------------------- DP parsing

const INF = 0x3fffffff;

// Shortest-path parse of one block under `tables`. Returns the token
// list in scratch.tokA/tokB (token count of them) plus the symbol
// frequencies of that parse, which the next iteration's Huffman codes
// are built from. A token is a literal byte (tokB < 0) or a match
// (tokA = length, tokB = distance).
function dpParse(data, start, n, tables) {
  const costs = scratch.costs;
  const choiceLen = scratch.choiceLen;
  const choiceDist = scratch.choiceDist;
  const lenA = scratch.lenA;
  const distA = scratch.distA;
  const lenB = scratch.lenB;
  const distB = scratch.distB;
  const litCost = tables.litCost;
  const lenCostByLen = tables.lenCostByLen;
  const distCostByDist = tables.distCostByDist;
  const d = data.subarray(start, start + n);
  costs.fill(INF, 0, n + 1);
  costs[0] = 0;
  for (let i = 0; i < n; i++) {
    const c = costs[i];
    if (c === INF) continue;
    const nc0 = c + litCost[d[i]];
    if (nc0 < costs[i + 1]) {
      costs[i + 1] = nc0;
      choiceLen[i + 1] = 0;
    }
    const la = lenA[i];
    if (la >= 3) {
      const dc = distCostByDist[distA[i]];
      const trials = LEN_TRIALS[la];
      for (let t = 0; t < trials.length; t++) {
        const len = trials[t];
        const nc = c + lenCostByLen[len] + dc;
        const j = i + len;
        if (nc < costs[j]) {
          costs[j] = nc;
          choiceLen[j] = len;
          choiceDist[j] = distA[i];
        }
      }
    }
    const lb = lenB[i];
    if (lb >= 3) {
      const dc = distCostByDist[distB[i]];
      const trials = LEN_TRIALS[lb];
      for (let t = 0; t < trials.length; t++) {
        const len = trials[t];
        const nc = c + lenCostByLen[len] + dc;
        const j = i + len;
        if (nc < costs[j]) {
          costs[j] = nc;
          choiceLen[j] = len;
          choiceDist[j] = distB[i];
        }
      }
    }
  }
  // Walk back from the end, collecting tokens in reverse.
  const tokA = scratch.tokA;
  const tokB = scratch.tokB;
  let count = 0;
  let t = n;
  while (t > 0) {
    const len = choiceLen[t];
    if (len === 0) {
      tokA[count] = d[t - 1];
      tokB[count] = -1;
      t--;
    } else {
      tokA[count] = len;
      tokB[count] = choiceDist[t];
      t -= len;
    }
    count++;
  }
  // Reverse the token list into forward order.
  for (let i = 0, j = count - 1; i < j; i++, j--) {
    const a = tokA[i];
    const b = tokB[i];
    tokA[i] = tokA[j];
    tokB[i] = tokB[j];
    tokA[j] = a;
    tokB[j] = b;
  }
  // Frequencies of this parse.
  const litFreq = scratch.litFreq;
  const distFreq = scratch.distFreq;
  litFreq.fill(0);
  distFreq.fill(0);
  for (let i = 0; i < count; i++) {
    if (tokB[i] < 0) {
      litFreq[tokA[i]]++;
    } else {
      litFreq[257 + LEN_SYM[tokA[i]]]++;
      distFreq[DIST_SYM[tokB[i]]]++;
    }
  }
  litFreq[256]++; // end of block
  return { tokA, tokB, count, litFreq, distFreq };
}

// --------------------------------------------------------------- emission

// RLE-encode a code-length sequence into ops [symbol, extra, extraBits]:
// 0..15 writes a length literally, 16 repeats the previous length 3..6
// times, 17 repeats zero 3..10 times, 18 repeats zero 11..138 times.
function encodeLengths(lengths) {
  const ops = [];
  let i = 0;
  const n = lengths.length;
  while (i < n) {
    const v = lengths[i];
    if (v === 0) {
      let run = 1;
      while (i + run < n && lengths[i + run] === 0) run++;
      let r = run;
      while (r >= 11) {
        const take = Math.min(r, 138);
        ops.push([18, take - 11, 7]);
        r -= take;
      }
      if (r >= 3) {
        ops.push([17, r - 3, 3]);
        r = 0;
      }
      while (r > 0) {
        ops.push([0, 0, 0]);
        r--;
      }
      i += run;
    } else {
      ops.push([v, 0, 0]);
      let run = 1;
      while (i + run < n && lengths[i + run] === v) run++;
      let r = run - 1;
      while (r >= 3) {
        const take = Math.min(r, 6);
        ops.push([16, take - 3, 2]);
        r -= take;
      }
      while (r > 0) {
        ops.push([v, 0, 0]);
        r--;
      }
      i += run;
    }
  }
  return ops;
}

function emitMatch(w, litRev, litLen, distRev, distLen, len, dist) {
  const s = LEN_SYM[len];
  w.writeBits(litRev[257 + s], litLen[257 + s]);
  if (LEN_EXTRA[s] !== 0) w.writeBits(len - LEN_BASE[s], LEN_EXTRA[s]);
  const ds = DIST_SYM[dist];
  w.writeBits(distRev[ds], distLen[ds]);
  if (DIST_EXTRA[ds] !== 0) w.writeBits(dist - DIST_BASE[ds], DIST_EXTRA[ds]);
}

// Plan a dynamic block's header from the code lengths: trim HLIT/HDIST,
// RLE-encode the length sequence, build the code-length code, and count
// the header's exact bit cost.
function dynamicPlan(litLen, distLen) {
  let hlit = 286;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const seq = new Uint8Array(hlit + hdist);
  seq.set(litLen.subarray(0, hlit), 0);
  seq.set(distLen.subarray(0, hdist), hlit);
  const ops = encodeLengths(seq);
  const clFreq = new Int32Array(19);
  for (let i = 0; i < ops.length; i++) clFreq[ops[i][0]]++;
  let distinct = 0;
  for (let s = 0; s < 19; s++) if (clFreq[s] > 0) distinct++;
  if (distinct < 2) clFreq[clFreq[0] === 0 ? 0 : 1]++;
  const clLen = huffmanLengths(clFreq, 7);
  let hclen = 4;
  for (let i = 0; i < 19; i++) if (clLen[CL_ORDER[i]] > 0) hclen = i + 1;
  if (hclen < 4) hclen = 4;
  let headerBits = 5 + 5 + 4 + hclen * 3;
  for (let i = 0; i < ops.length; i++) headerBits += clLen[ops[i][0]] + ops[i][2];
  return { hlit, hdist, hclen, clLen, ops, headerBits };
}

// Exact bit cost of a parse's tokens (end-of-block symbol included),
// under the dynamic codes and under the fixed codes. The three header
// bits and the dynamic header itself are not counted here.
function tokenCosts(parse, litLen, distLen) {
  const tokA = parse.tokA;
  const tokB = parse.tokB;
  let dyn = litLen[256];
  let fix = 7;
  for (let i = 0; i < parse.count; i++) {
    if (tokB[i] < 0) {
      dyn += litLen[tokA[i]];
      fix += FIXED_LIT_LEN[tokA[i]];
    } else {
      const s = LEN_SYM[tokA[i]];
      dyn += litLen[257 + s] + LEN_EXTRA[s];
      fix += FIXED_LIT_LEN[257 + s] + LEN_EXTRA[s];
      const ds = DIST_SYM[tokB[i]];
      dyn += distLen[ds] + DIST_EXTRA[ds];
      fix += 5 + DIST_EXTRA[ds];
    }
  }
  return { dyn, fix };
}

// Write the tokens of a parse with dynamic Huffman codes (header
// included, but not the block's first three bits).
function emitDynamic(w, parse, litLen, distLen, plan) {
  w.writeBits(plan.hlit - 257, 5);
  w.writeBits(plan.hdist - 1, 5);
  w.writeBits(plan.hclen - 4, 4);
  const clRev = canonicalCodes(plan.clLen);
  for (let i = 0; i < plan.hclen; i++) w.writeBits(plan.clLen[CL_ORDER[i]], 3);
  for (let i = 0; i < plan.ops.length; i++) {
    const op = plan.ops[i];
    w.writeBits(clRev[op[0]], plan.clLen[op[0]]);
    if (op[2] !== 0) w.writeBits(op[1], op[2]);
  }
  const litRev = canonicalCodes(litLen);
  const distRev = canonicalCodes(distLen);
  const tokA = parse.tokA;
  const tokB = parse.tokB;
  for (let i = 0; i < parse.count; i++) {
    if (tokB[i] < 0) {
      w.writeBits(litRev[tokA[i]], litLen[tokA[i]]);
    } else {
      emitMatch(w, litRev, litLen, distRev, distLen, tokA[i], tokB[i]);
    }
  }
  w.writeBits(litRev[256], litLen[256]);
}

// Write the tokens of a parse with the fixed Huffman codes.
function emitFixed(w, parse) {
  const tokA = parse.tokA;
  const tokB = parse.tokB;
  for (let i = 0; i < parse.count; i++) {
    if (tokB[i] < 0) {
      w.writeBits(FIXED_LIT_REV[tokA[i]], FIXED_LIT_LEN[tokA[i]]);
    } else {
      const s = LEN_SYM[tokA[i]];
      w.writeBits(FIXED_LIT_REV[257 + s], FIXED_LIT_LEN[257 + s]);
      if (LEN_EXTRA[s] !== 0) w.writeBits(tokA[i] - LEN_BASE[s], LEN_EXTRA[s]);
      const ds = DIST_SYM[tokB[i]];
      w.writeBits(FIXED_DIST_REV[ds], 5);
      if (DIST_EXTRA[ds] !== 0) w.writeBits(tokB[i] - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.writeBits(FIXED_LIT_REV[256], 7);
}

// Write the block's bytes uncompressed (stored blocks of <= 65535 bytes).
// Every chunk but the last carries BFINAL=0; the last carries isLast.
function emitStored(w, data, start, end, isLast) {
  let at = start;
  for (;;) {
    const chunk = Math.min(65535, end - at);
    const last = at + chunk === end;
    w.writeBits(isLast && last ? 1 : 0, 1);
    w.writeBits(0, 2);
    w.align();
    w.writeByte(chunk & 0xff);
    w.writeByte((chunk >> 8) & 0xff);
    w.writeByte((~chunk) & 0xff);
    w.writeByte(((~chunk) >> 8) & 0xff);
    while (w.pos + chunk > w.buf.length) w.grow();
    w.buf.set(data.subarray(at, at + chunk), w.pos);
    w.pos += chunk;
    at += chunk;
    if (last) break;
  }
}

// Parse and emit one block, keeping the smallest of its dynamic, fixed
// and stored forms. The first three bits (BFINAL/BTYPE) are written by
// the caller of the chosen form; here they are part of each attempt.
// `distances` are extra match distances to check at every position
// (for example row strides of the filtered data); they only add
// candidates, never change what is a valid match.
function emitBlock(data, start, end, isLast, w, distances) {
  const n = end - start;
  ensureScratch(n);
  findMatches(data, start, n, distances);
  let parse = dpParse(data, start, n, FIXED_TABLES);
  let litLen = huffmanLengths(parse.litFreq, 15);
  let distLen = huffmanLengths(parse.distFreq, 15);
  if (parse.distFreq.every((f) => f === 0)) {
    // No match at all: give the distance code two symbols so the
    // dynamic header still holds a complete code.
    const df = Int32Array.from(parse.distFreq);
    df[0] = 1;
    df[1] = 1;
    distLen = huffmanLengths(df, 15);
  }
  for (let pass = 1; pass <= DYNAMIC_PASSES; pass++) {
    parse = dpParse(data, start, n, costTables(litLen, distLen));
    litLen = huffmanLengths(parse.litFreq, 15);
    distLen = huffmanLengths(parse.distFreq, 15);
    if (parse.distFreq.every((f) => f === 0)) {
      const df = Int32Array.from(parse.distFreq);
      df[0] = 1;
      df[1] = 1;
      distLen = huffmanLengths(df, 15);
    }
  }
  const plan = dynamicPlan(litLen, distLen);
  const costs = tokenCosts(parse, litLen, distLen);
  const dynBits = 3 + plan.headerBits + costs.dyn;
  const fixBits = 3 + costs.fix;
  const startBits = w.bitLength();
  const chunks = Math.max(1, Math.ceil(n / 65535));
  const storedBits =
    3 + ((8 - ((startBits + 3) % 8)) % 8) + chunks * 32 + (chunks - 1) * 8 + n * 8;
  if (dynBits <= fixBits && dynBits <= storedBits) {
    w.writeBits(isLast ? 1 : 0, 1);
    w.writeBits(2, 2);
    emitDynamic(w, parse, litLen, distLen, plan);
  } else if (fixBits <= storedBits) {
    w.writeBits(isLast ? 1 : 0, 1);
    w.writeBits(1, 2);
    emitFixed(w, parse);
  } else {
    emitStored(w, data, start, end, isLast);
  }
}

// ------------------------------------------------------------------ entry

// Compress `data` into one zlib stream (RFC 1950) with optimal parsing.
// The result is deterministic for a given input. `distances` (optional)
// names extra match distances to check at every position; see
// findMatches.
export function deflateOptimal(data, distances) {
  const w = new BitWriter(data.length + 2048);
  w.writeByte(0x78);
  w.writeByte(0x9c);
  const n = data.length;
  if (n === 0) {
    w.writeBits(1, 1);
    w.writeBits(1, 2);
    w.writeBits(FIXED_LIT_REV[256], 7);
  } else {
    let pos = 0;
    while (pos < n) {
      const end = Math.min(n, pos + BLOCK_SIZE);
      emitBlock(data, pos, end, end === n, w, distances);
      pos = end;
    }
  }
  w.align();
  const body = w.bytes();
  const out = new Uint8Array(body.length + 4);
  out.set(body, 0);
  const ad = adler32(data);
  out[body.length] = (ad >>> 24) & 0xff;
  out[body.length + 1] = (ad >>> 16) & 0xff;
  out[body.length + 2] = (ad >>> 8) & 0xff;
  out[body.length + 3] = ad & 0xff;
  return out;
}
