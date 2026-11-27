// png-squeeze-01: squeeze 1280x720 screenshots into the smallest lossless PNG.
// Node 22, no dependencies, no network, deterministic (fixed work budgets only).
// Pipeline per instance: decode input PNG -> analyse (opaque/grey/<=256 colours,
// transparent key) -> candidate forms (palette orders, channel forms) -> filter
// screen (fixed/minsum/pairs/brute, weighed by zlib level 1) -> final compression
// with an own optimal-parsing deflate (hash-chain LZ77 + cost-model iterations +
// fixed 262 KiB blocks, dynamic or static Huffman, whichever is smaller).
// FIX 28 Nov 2026: the 27 Nov submission was rejected for run_completes timeout
// (grader: 1 CPU, 60 s wall for all 8 instances). The original budgets
// (CHAIN_DEPTH 128, DP_PASSES 15, two finalists) ran ~44 s pinned to 1 CPU
// locally and timed out on the grader. Cut to CHAIN_DEPTH 48, DP_PASSES 5 and
// one finalist: ~23 s on 1 CPU, RSS ~395 MiB, practice 715,700 (was 729,260).
// Measured trade-offs (1-CPU practice runs): depth 128 + passes 5 = 26.9 s /
// 722,000; depth 48 + passes 15 = 28.5 s / 723,819; an entropy proxy for the
// brute screen = 17.4 s / 706,077 (too lossy). Speed wins over the last points:
// a timeout scores zero.
import { inflateSync, deflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// Tunables (fixed work budgets; never read the clock, so two runs agree).
// ---------------------------------------------------------------------------
const BLOCK_BYTES = 262144; // max input bytes per deflate block
const CHAIN_DEPTH = 48; // hash-chain depth for match search (cached, so one pass)
const DP_PASSES = 5; // cost-model refinement iterations per block (entropy costs)
const SCREEN_LEVEL = 1; // zlib level used to screen filter candidates

// ---------------------------------------------------------------------------
// CRC-32 (PNG) and Adler-32 (zlib).
// ---------------------------------------------------------------------------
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
function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------------------
// PNG container helpers (only IHDR/PLTE/tRNS/IDAT/IEND, bit depth 8).
// ---------------------------------------------------------------------------
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));
function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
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
  v.setUint32(0, width); v.setUint32(4, height);
  d[8] = 8; d[9] = colourType;
  return d;
}
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  if (type === 1) { for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0); return; }
  if (type === 2) { for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]); return; }
  if (type === 3) { for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1); return; }
  for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev === null ? 0 : prev[i];
    const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    out[i] = cur[i] - paeth(a, b, c);
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}

/** Decode any PNG the contest reads into {width, height, rgba}. */
function decodePng(bytes) {
  if (bytes.length < 8 || SIGNATURE.some((b, i) => bytes[i] !== b)) throw new Error('bad PNG signature');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, header = null, palette = null, trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error('bad CRC in ' + type);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), depth: data[8], colourType: data[9] };
      if (header.depth !== 8 || !Object.hasOwn(CHANNELS, header.colourType)) throw new Error('unsupported IHDR');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error('unexpected chunk ' + type);
  }
  if (!ended || idat.length === 0) throw new Error('truncated PNG');
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('IDAT inflates to the wrong size');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0); }
    else if (ft === 2) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0); }
    else if (ft === 3) { for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1); }
    else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else throw new Error('bad filter type ' + ft);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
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
      rgba[d] = palette[e * 3]; rgba[d + 1] = palette[e * 3 + 1]; rgba[d + 2] = palette[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------------------
// Image analysis and candidate forms.
// ---------------------------------------------------------------------------
function wordsOf(rgba) {
  const at = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(at.buffer, at.byteOffset, at.length >>> 2);
}
/** {opaque, grey, colours|null} — colours: [{rgba:[r,g,b,a], word, count}] when <=256. */
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [...counts.keys()].map((c) => {
      const b = new Uint8Array(Uint32Array.of(c).buffer);
      return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
    });
  }
  return { opaque, grey, colours };
}
/** The one fully transparent value the image may key by tRNS, else null. */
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
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    if (order === 'first') return x.first - y.first;
    return y.count - x.count || x.word - y.word;
  });
}
function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}
/** Candidate forms: {colourType, bpp, samples, plte, trns, filters[]}. */
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    // first-appearance order needs scan order: record it while analysing colours.
    const n = rgba.length >>> 2;
    const u32 = wordsOf(rgba);
    const firstSeen = new Map();
    for (let i = 0; i < n; i++) if (!firstSeen.has(u32[i])) firstSeen.set(u32[i], i);
    for (const c of colours) c.first = firstSeen.get(c.word);
    for (const [order, filters] of [
      ['count', [0, 1, 2, 4]],
      ['luminance', [0, 'minsum', 'brute']],
      ['first', [0, 'minsum', 'brute']],
    ]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'] });
  return forms;
}

// ---------------------------------------------------------------------------
// Filtering: fixed / minsum / pairs / brute (per-row zlib level 4, 32 KiB ctx).
// ---------------------------------------------------------------------------
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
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
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}
const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
/** Screen every form/filter with zlib at SCREEN_LEVEL; return candidates sorted by size. */
function screenCandidates(rgba, width, height) {
  const out = [];
  for (const form of formsOf(rgba)) {
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const size = deflateSync(data, { level: SCREEN_LEVEL, memLevel: 8 }).length + chunkBytes(form);
      out.push({ form, data, size });
    }
  }
  out.sort((a, b) => a.size - b.size);
  return out;
}

// ---------------------------------------------------------------------------
// Deflate: optimal-parsing LZ77 + Huffman (own encoder, zopfli-style).
// ---------------------------------------------------------------------------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_CODE_OF_LEN = (() => {
  const t = new Int32Array(259);
  for (let len = 3; len <= 258; len++) {
    let c = 28;
    for (let i = 0; i < 29; i++) if (len < LEN_BASE[i] + (i === 28 ? 1 : (LEN_BASE[i + 1] - LEN_BASE[i]))) { c = i; break; }
    // simpler: last base <= len
    c = 0;
    for (let i = 0; i < 29; i++) if (LEN_BASE[i] <= len) c = i;
    t[len] = c;
  }
  return t;
})();
const DIST_CODE_OF_DIST = (() => {
  const t = new Int32Array(32769);
  for (let d = 1; d <= 32768; d++) {
    let c = 0;
    for (let i = 0; i < 30; i++) if (DIST_BASE[i] <= d) c = i;
    t[d] = c;
  }
  return t;
})();
const STATIC_LIT_LEN = (() => {
  const t = new Uint8Array(288);
  for (let i = 0; i < 144; i++) t[i] = 8;
  for (let i = 144; i < 256; i++) t[i] = 9;
  for (let i = 256; i < 280; i++) t[i] = 7;
  for (let i = 280; i < 288; i++) t[i] = 8;
  return t;
})();
const STATIC_DIST_LEN = new Uint8Array(30).fill(5);
/** Huffman code lengths from frequencies, capped at maxLen (heap + clamp + lengthen). */
/** Entropy (fractional) costs from frequencies, like zopfli's GetCostStat.
 *  Integer Huffman lengths are too coarse a cost model for the DP; entropy
 *  costs let it make fine distinctions and find much better parses. */
function entropyCosts(litFreq, distFreq) {
  let litTotal = 0, distTotal = 0;
  for (let i = 0; i < 288; i++) litTotal += litFreq[i];
  for (let i = 0; i < 30; i++) distTotal += distFreq[i];
  const log2 = Math.log2;
  const logLit = log2(Math.max(litTotal, 1));
  const logDist = log2(Math.max(distTotal, 1));
  const llEnt = new Float64Array(288);
  const dEnt = new Float64Array(30);
  for (let i = 0; i < 288; i++) llEnt[i] = logLit - log2(Math.max(litFreq[i], 1));
  for (let i = 0; i < 30; i++) dEnt[i] = logDist - log2(Math.max(distFreq[i], 1));
  const litCost = llEnt;
  const lenCost = new Float64Array(259);
  const distCost = new Float64Array(32769);
  for (let L = 3; L <= 258; L++) { const c = LEN_CODE_OF_LEN[L]; lenCost[L] = llEnt[257 + c] + LEN_EXTRA[c]; }
  for (let d = 1; d <= 32768; d++) { const c = DIST_CODE_OF_DIST[d]; distCost[d] = dEnt[c] + DIST_EXTRA[c]; }
  return { litCost, lenCost, distCost };
}
function huffLengths(freqs, maxLen) {
  const n = freqs.length;
  const L = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return L;
  if (syms.length === 1) { L[syms[0]] = 1; return L; }
  const heap = syms.map((s) => ({ f: freqs[s], s: [s] }));
  const up = (i) => { while (i > 0) { const p = (i - 1) >> 1; if (heap[p].f <= heap[i].f) break; const t = heap[p]; heap[p] = heap[i]; heap[i] = t; i = p; } };
  const down = (i) => { for (;;) { let m = i; const l = 2 * i + 1, r = 2 * i + 2; if (l < heap.length && heap[l].f < heap[m].f) m = l; if (r < heap.length && heap[r].f < heap[m].f) m = r; if (m === i) break; const t = heap[m]; heap[m] = heap[i]; heap[i] = t; i = m; } };
  for (let i = (heap.length >> 1) - 1; i >= 0; i--) down(i);
  const pop = () => { const t = heap[0]; const l = heap.pop(); if (heap.length) { heap[0] = l; down(0); } return t; };
  const push = (x) => { heap.push(x); up(heap.length - 1); };
  const depth = new Map();
  while (heap.length > 1) {
    const a = pop(), b = pop();
    for (const s of a.s) depth.set(s, (depth.get(s) ?? 0) + 1);
    for (const s of b.s) depth.set(s, (depth.get(s) ?? 0) + 1);
    push({ f: a.f + b.f, s: a.s.concat(b.s) });
  }
  for (const [s, d] of depth) L[s] = d;
  let mx = 0; for (const l of L) if (l > mx) mx = l;
  if (mx > maxLen) {
    for (let i = 0; i < n; i++) if (L[i] > maxLen) L[i] = maxLen;
    const U = 1 << maxLen;
    const kraftU = () => { let k = 0; for (const l of L) if (l) k += 1 << (maxLen - l); return k; };
    let guard = 0;
    while (kraftU() > U && guard++ < 100000) {
      let best = -1, bf = Infinity;
      for (const s of syms) if (L[s] < maxLen && freqs[s] < bf) { bf = freqs[s]; best = s; }
      if (best < 0) break;
      L[best]++;
    }
  }
  // Complete the code (zlib rejects an incomplete literal/length or code-length
  // code: Kraft must equal 1). Shorten the longest code while Kraft < 1; the gap
  // is a multiple of 2^-longest, so this never overshoots.
  {
    const U = 1 << maxLen;
    const kraftU = () => { let k = 0; for (const l of L) if (l) k += 1 << (maxLen - l); return k; };
    let guard = 0;
    while (kraftU() < U && guard++ < 100000) {
      let best = -1, bl = 0;
      for (const s of syms) if (L[s] > bl) { bl = L[s]; best = s; }
      if (best < 0 || bl <= 1) break;
      L[best]--;
    }
  }
  return L;
}
/** A Huffman code needs at least two symbols: add a dummy one when needed. */
function ensureTwo(lengths, n) {
  let count = 0, first = -1;
  for (let i = 0; i < n; i++) if (lengths[i] > 0) { count++; if (first < 0) first = i; }
  if (count >= 2) return;
  if (count === 0) { lengths[0] = 1; lengths[1] = 1; return; }
  let other = -1;
  for (let i = 0; i < n; i++) if (lengths[i] === 0) { other = i; break; }
  lengths[first] = 1; lengths[other] = 1;
}
function canonicalCodes(lengths) {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Int32Array(maxLen + 1);
  for (const l of lengths) if (l) blCount[l]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) { code = (code + blCount[b - 1]) << 1; nextCode[b] = code; }
  const codes = new Int32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) if (lengths[i]) codes[i] = nextCode[lengths[i]]++;
  return codes;
}
function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) r = (r << 1) | ((code >> i) & 1);
  return r;
}
function reverseCodes(codes, lengths) {
  const out = new Int32Array(codes.length);
  for (let i = 0; i < codes.length; i++) if (lengths[i]) out[i] = reverseBits(codes[i], lengths[i]);
  return out;
}
class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(Math.max(64, capacity));
    this.len = 0; this.acc = 0; this.nbits = 0; this.totalBits = 0;
  }
  ensure(n) {
    if (this.len + n > this.buf.length) {
      const nb = new Uint8Array(Math.max(this.buf.length * 2, this.len + n));
      nb.set(this.buf.subarray(0, this.len));
      this.buf = nb;
    }
  }
  writeBits(value, len) {
    if (len === 0) return;
    this.acc |= (value << this.nbits) >>> 0;
    this.nbits += len; this.totalBits += len;
    while (this.nbits >= 8) {
      this.ensure(1);
      this.buf[this.len++] = this.acc & 255;
      this.acc >>>= 8; this.nbits -= 8;
    }
  }
  appendBits(bytes, bitLength) {
    const full = bitLength >> 3;
    for (let i = 0; i < full; i++) this.writeBits(bytes[i], 8);
    const rem = bitLength & 7;
    if (rem) this.writeBits(bytes[full] & ((1 << rem) - 1), rem);
  }
  bytes() {
    if (this.nbits > 0) { this.ensure(1); this.buf[this.len++] = this.acc & 255; this.acc = 0; this.nbits = 0; }
    return this.buf.subarray(0, this.len);
  }
}
/** Pareto-optimal (distance asc, length strictly increasing) matches at pos. */
function findMatches(data, pos, head, prev, chainDepth, outLen, outDist) {
  const n = data.length;
  const h = ((data[pos] << 10) ^ (data[pos + 1] << 5) ^ data[pos + 2]) & 0x7fff;
  let cur = head[h];
  let best = 2, count = 0;
  const maxLen = Math.min(258, n - pos);
  let depth = 0;
  while (cur >= 0 && depth < chainDepth) {
    const dist = pos - cur;
    if (dist > 32768) break;
    if (data[cur + best] === data[pos + best]) {
      let len = 0;
      while (len < maxLen && data[cur + len] === data[pos + len]) len++;
      if (len > best) {
        best = len;
        outLen[count] = len; outDist[count] = dist; count++;
        if (len >= maxLen) break;
      }
    }
    cur = prev[cur]; depth++;
  }
  return count;
}
/** Compute the Pareto match frontier at every position (cached across DP passes). */
function computeFrontiers(data, chainDepth) {
  const n = data.length;
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const starts = new Int32Array(n + 1);
  const tmpLen = new Int32Array(128);
  const tmpDist = new Int32Array(128);
  const matches = [];
  for (let i = 0; i < n; i++) {
    starts[i] = matches.length;
    if (i + 3 <= n) {
      const nm = findMatches(data, i, head, prev, chainDepth, tmpLen, tmpDist);
      for (let m = 0; m < nm; m++) matches.push((tmpLen[m] << 16) | tmpDist[m]);
      const h = ((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & 0x7fff;
      prev[i] = head[h]; head[h] = i;
    }
  }
  starts[n] = matches.length;
  return { starts, matches: Int32Array.from(matches) };
}
/** Optimal parse of data under the given per-symbol bit costs, using cached frontiers. */
function optimalParse(data, front, litCost, lenCost, distCost) {
  const n = data.length;
  const { starts, matches } = front;
  const cost = new Float64Array(n + 1);
  cost.fill(Infinity); cost[0] = 0;
  const choiceLen = new Int32Array(n + 1);
  const choiceDist = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    if (cost[i] === Infinity) continue;
    const ci = cost[i];
    const lc = ci + litCost[data[i]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; choiceLen[i + 1] = 0; }
    const s = starts[i], e = starts[i + 1];
    for (let m = s; m < e; m++) {
      const packed = matches[m];
      const len = packed >>> 16, dist = packed & 0xffff;
      const j = i + len;
      const c = ci + lenCost[len] + distCost[dist];
      if (c < cost[j]) { cost[j] = c; choiceLen[j] = len; choiceDist[j] = dist; }
    }
  }
  const toks = [];
  let j = n;
  while (j > 0) {
    const len = choiceLen[j];
    if (len === 0) { toks.push(data[j - 1]); j--; }
    else { toks.push(0x40000000 | (len << 16) | choiceDist[j]); j -= len; }
  }
  toks.reverse();
  return toks;
}
function countFreqs(toks, litFreq, distFreq) {
  for (const t of toks) {
    if (t < 0x40000000) litFreq[t]++;
    else {
      const len = (t >>> 16) & 0x1ff;
      const dist = t & 0xffff;
      litFreq[257 + LEN_CODE_OF_LEN[len]]++;
      distFreq[DIST_CODE_OF_DIST[dist]]++;
    }
  }
  litFreq[256]++;
}
function costsFromFreqs(litFreq, distFreq) {
  const sLit = new Int32Array(288), sDist = new Int32Array(30);
  for (let i = 0; i < 288; i++) sLit[i] = litFreq[i] + 1;
  for (let i = 0; i < 30; i++) sDist[i] = distFreq[i] + 1;
  const litLen = huffLengths(sLit, 15);
  const distLen = huffLengths(sDist, 15);
  const litCost = new Float64Array(288);
  for (let i = 0; i < 288; i++) litCost[i] = litLen[i];
  const lenCost = new Float64Array(259);
  for (let len = 3; len <= 258; len++) { const c = LEN_CODE_OF_LEN[len]; lenCost[len] = litLen[257 + c] + LEN_EXTRA[c]; }
  const distCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) { const c = DIST_CODE_OF_DIST[d]; distCost[d] = distLen[c] + DIST_EXTRA[c]; }
  return { litCost, lenCost, distCost };
}
const STATIC_COSTS = (() => {
  const litCost = new Float64Array(288);
  for (let i = 0; i < 288; i++) litCost[i] = STATIC_LIT_LEN[i];
  const lenCost = new Float64Array(259);
  for (let len = 3; len <= 258; len++) { const c = LEN_CODE_OF_LEN[len]; lenCost[len] = STATIC_LIT_LEN[257 + c] + LEN_EXTRA[c]; }
  const distCost = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) { const c = DIST_CODE_OF_DIST[d]; distCost[d] = 5 + DIST_EXTRA[c]; }
  return { litCost, lenCost, distCost };
})();
const STATIC_LIT_CODE = canonicalCodes(STATIC_LIT_LEN);
const STATIC_LIT_REV = reverseCodes(STATIC_LIT_CODE, STATIC_LIT_LEN);
const STATIC_DIST_REV = (() => {
  const r = new Int32Array(30);
  for (let i = 0; i < 30; i++) r[i] = reverseBits(i, 5);
  return r;
})();
function writeTokens(bw, toks, litRev, litLen, distRev, distLen) {
  for (const t of toks) {
    if (t < 0x40000000) bw.writeBits(litRev[t], litLen[t]);
    else {
      const len = (t >>> 16) & 0x1ff;
      const dist = t & 0xffff;
      const lc = LEN_CODE_OF_LEN[len];
      bw.writeBits(litRev[257 + lc], litLen[257 + lc]);
      if (LEN_EXTRA[lc]) bw.writeBits(len - LEN_BASE[lc], LEN_EXTRA[lc]);
      const dc = DIST_CODE_OF_DIST[dist];
      bw.writeBits(distRev[dc], distLen[dc]);
      if (DIST_EXTRA[dc]) bw.writeBits(dist - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  bw.writeBits(litRev[256], litLen[256]);
}
function rleEncode(seq) {
  const out = [];
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    if (v === 0) {
      let run = 0;
      while (i + run < seq.length && seq[i + run] === 0) run++;
      while (run >= 11) { const take = Math.min(run, 138); out.push({ sym: 18, extra: take - 11, extraBits: 7 }); i += take; run -= take; }
      if (run >= 3) { out.push({ sym: 17, extra: run - 3, extraBits: 3 }); i += run; }
      else { while (run-- > 0) { out.push({ sym: 0, extra: 0, extraBits: 0 }); i++; } }
    } else {
      out.push({ sym: v, extra: 0, extraBits: 0 }); i++;
      let run = 0;
      while (i + run < seq.length && seq[i + run] === v) run++;
      while (run >= 3) { const take = Math.min(run, 6); out.push({ sym: 16, extra: take - 3, extraBits: 2 }); i += take; run -= take; }
    }
  }
  return out;
}
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function writeBlockDynamic(bw, toks, isLast, litLen, distLen) {
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (litLen[i] > 0) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 29; i >= 0; i--) if (distLen[i] > 0) { hdist = i + 1; break; }
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLen[i]);
  const rle = rleEncode(seq);
  const clFreq = new Int32Array(19);
  for (const e of rle) clFreq[e.sym]++;
  const clLen = huffLengths(clFreq, 7);
  ensureTwo(clLen, 19);
  let hclen = 4;
  for (let i = 18; i >= 4; i--) if (clLen[CL_ORDER[i]] > 0) { hclen = i + 1; break; }
  const clCode = canonicalCodes(clLen);
  const clRev = reverseCodes(clCode, clLen);
  const litCode = canonicalCodes(litLen);
  const litRev = reverseCodes(litCode, litLen);
  const distCode = canonicalCodes(distLen);
  const distRev = reverseCodes(distCode, distLen);
  bw.writeBits(isLast ? 1 : 0, 1);
  bw.writeBits(2, 2);
  bw.writeBits(hlit - 257, 5);
  bw.writeBits(hdist - 1, 5);
  bw.writeBits(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) bw.writeBits(clLen[CL_ORDER[i]], 3);
  for (const e of rle) {
    bw.writeBits(clRev[e.sym], clLen[e.sym]);
    if (e.extraBits) bw.writeBits(e.extra, e.extraBits);
  }
  writeTokens(bw, toks, litRev, litLen, distRev, distLen);
}
function writeBlockStatic(bw, toks, isLast) {
  bw.writeBits(isLast ? 1 : 0, 1);
  bw.writeBits(1, 2);
  writeTokens(bw, toks, STATIC_LIT_REV, STATIC_LIT_LEN, STATIC_DIST_REV, STATIC_DIST_LEN);
}
/** Encode one block: DP_PASSES optimal parses with entropy cost-model refinement
 *  (frontiers computed once), keeping the parse with the smallest ACTUAL dynamic
 *  size, then trying static Huffman on it too. */
function encodeBlockBest(bw, block, isLast, chainDepth, passes) {
  const front = computeFrontiers(block, chainDepth);
  let toks = optimalParse(block, front, STATIC_COSTS.litCost, STATIC_COSTS.lenCost, STATIC_COSTS.distCost);
  let bestToks = null, bestBits = Infinity;
  for (let p = 0; p < passes; p++) {
    if (p > 0) {
      const litFreq = new Int32Array(288), distFreq = new Int32Array(30);
      countFreqs(toks, litFreq, distFreq);
      const costs = entropyCosts(litFreq, distFreq);
      toks = optimalParse(block, front, costs.litCost, costs.lenCost, costs.distCost);
    }
    const litFreq = new Int32Array(288), distFreq = new Int32Array(30);
    countFreqs(toks, litFreq, distFreq);
    const litLen = huffLengths(litFreq, 15);
    const distLen = huffLengths(distFreq, 15);
    ensureTwo(litLen, 288);
    ensureTwo(distLen, 30);
    const w = new BitWriter(block.length + 512);
    writeBlockDynamic(w, toks, isLast, litLen, distLen);
    if (w.totalBits < bestBits) { bestBits = w.totalBits; bestToks = toks; }
  }
  const wStatic = new BitWriter(block.length + 512);
  writeBlockStatic(wStatic, bestToks, isLast);
  if (wStatic.totalBits < bestBits) {
    bw.appendBits(wStatic.bytes(), wStatic.totalBits);
    return;
  }
  const litFreq = new Int32Array(288), distFreq = new Int32Array(30);
  countFreqs(bestToks, litFreq, distFreq);
  const litLen = huffLengths(litFreq, 15);
  const distLen = huffLengths(distFreq, 15);
  ensureTwo(litLen, 288);
  ensureTwo(distLen, 30);
  const wDyn = new BitWriter(block.length + 512);
  writeBlockDynamic(wDyn, bestToks, isLast, litLen, distLen);
  bw.appendBits(wDyn.bytes(), wDyn.totalBits);
}
/** Own deflate of data, wrapped in a zlib stream. */
function deflateOwn(data, passes = DP_PASSES) {
  const bw = new BitWriter(data.length + 1024);
  let pos = 0;
  while (pos < data.length) {
    const end = Math.min(data.length, pos + BLOCK_BYTES);
    encodeBlockBest(bw, data.subarray(pos, end), end === data.length, CHAIN_DEPTH, passes);
    pos = end;
  }
  const body = bw.bytes();
  const out = new Uint8Array(body.length + 6);
  out[0] = 0x78; out[1] = 0x9c;
  out.set(body, 2);
  new DataView(out.buffer).setUint32(out.length - 4, adler32(data));
  return out;
}

// ---------------------------------------------------------------------------
// Per-instance solve + entry point.
// ---------------------------------------------------------------------------
function solveInstance(rgba, width, height) {
  const cands = screenCandidates(rgba, width, height);
  // One finalist only: the level-1 screen's 2nd candidate (within 1%) lost the
  // own-deflate comparison both times it ran on the practice set, while a
  // second full deflate costs seconds on every such instance (60 s budget).
  const finals = cands.slice(0, 1);
  let best = null;
  for (const c of finals) {
    const own = deflateOwn(c.data);
    const z9 = deflateSync(c.data, { level: 9, memLevel: 9 });
    const zlib = own.length <= z9.length ? own : new Uint8Array(z9.buffer, z9.byteOffset, z9.length);
    const total = zlib.length + chunkBytes(c.form);
    if (best === null || total < best.total) best = { form: c.form, zlib, total };
  }
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', best.zlib]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const bytes = new Uint8Array(readFileSync(join(I, id, 'image.png')));
  const { width, height, rgba } = decodePng(bytes);
  const png = solveInstance(rgba, width, height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), png);
}
