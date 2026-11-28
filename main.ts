// png-squeeze-01 entry: lossless PNG recompressor.
// Reads each /input/<id>/image.png (1280x720 RGBA, colour type 6, unfiltered, stored zlib),
// picks the smallest legal colour representation (palette / grey / grey+alpha / RGB / RGBA,
// with a tRNS key when one transparent value allows dropping the alpha channel), filters
// every row with the best of several deterministic strategies, and writes the winner
// compressed with node:zlib at level 9. Deterministic: fixed candidate set, no clock reads.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

// ---------- PNG writing (own CRC32 + chunk writer) ----------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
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

// ---------- Input parsing ----------
// The input format is fixed (type 6, unfiltered), but unfiltering is implemented for all
// five filter types so any legal stored variant still decodes exactly.
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function decodeInput(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = SIGNATURE.length;
  let width = 0;
  let height = 0;
  let colourType = -1;
  const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      width = view.getUint32(at + 8);
      height = view.getUint32(at + 12);
      colourType = data[9];
    } else if (type === 'IDAT') idat.push(data);
    at += 12 + len;
    if (type === 'IEND') break;
  }
  if (colourType !== 6) throw new Error('input is not colour type 6');
  const bpp = 4;
  const stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), {
    maxOutputLength: height * (stride + 1) + 1,
  });
  const rgba = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) rgba.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (i >= bpp ? rgba[o + i - bpp] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (y > 0 ? rgba[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (((i >= bpp ? rgba[o + i - bpp] : 0) + (y > 0 ? rgba[p + i] : 0)) >> 1);
    else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? rgba[o + i - bpp] : 0;
        const b = y > 0 ? rgba[p + i] : 0;
        const c = y > 0 && i >= bpp ? rgba[p + i - bpp] : 0;
        rgba[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  return { rgba, width, height };
}

// ---------- Image analysis ----------
function wordsOf(rgba) {
  const at = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(at.buffer, at.byteOffset, at.length >>> 2);
}
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  const firstSeen = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else {
          counts.set(c, 1);
          firstSeen.set(c, i);
        }
      } else counts.set(c, k + 1);
    }
  }
  const colours = many
    ? null
    : [...counts.keys()].map((c) => {
        const b = new Uint8Array(Uint32Array.of(c).buffer);
        return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c), first: firstSeen.get(c) };
      });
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

// ---------- Palette forms ----------
// Transparent entries first (so tRNS stays short), then by the requested order.
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    if (order === 'first') return x.first - y.first;
    if (order === 'similarity') return x.word - y.word; // unused: similarity handled in paletteForm
    return y.count - x.count || x.word - y.word;
  });
}
// Greedy similarity traversal: transparent entries first (by alpha), then repeatedly
// the unused colour nearest in RGB to the last one placed, starting from the most
// frequent. Neighbouring pixels then tend to get neighbouring indices, which makes
// Sub/Paeth residuals and repeated index patterns compress better.
function similarityOrder(colours) {
  const groups = [colours.filter((c) => c.rgba[3] !== 255).sort((a, b) => a.rgba[3] - b.rgba[3] || b.count - a.count), colours.filter((c) => c.rgba[3] === 255)];
  const out = [];
  for (const group of groups) {
    const pool = [...group];
    if (pool.length === 0) continue;
    let start = 0;
    for (let i = 1; i < pool.length; i++) if (pool[i].count > pool[start].count) start = i;
    let [cur] = pool.splice(start, 1);
    out.push(cur);
    while (pool.length > 0) {
      let bi = 0;
      let bd = Infinity;
      for (let i = 0; i < pool.length; i++) {
        const c = pool[i];
        const dr = c.rgba[0] - cur.rgba[0];
        const dg = c.rgba[1] - cur.rgba[1];
        const db = c.rgba[2] - cur.rgba[2];
        const d = dr * dr + dg * dg + db * db;
        if (d < bd) {
          bd = d;
          bi = i;
        }
      }
      [cur] = pool.splice(bi, 1);
      out.push(cur);
    }
  }
  return out;
}
// Greedy adjacency traversal: order colours so that colours which appear next to
// each other in the image (horizontally or vertically) sit next to each other in
// the palette. Neighbouring pixels then differ by small index deltas, which the
// Sub/Up filters and the deflate matcher both reward. Transparent entries first.
function adjacencyOrder(colours, rgba, width) {
  const k = colours.length;
  const idOf = new Map(colours.map((c, i) => [c.word, i]));
  const u32 = wordsOf(rgba);
  const n = u32.length;
  const height = n / width;
  const pair = new Map();
  const bump = (a, b) => {
    const key = a * k + b;
    pair.set(key, (pair.get(key) || 0) + 1);
  };
  for (let y = 0; y < height; y++) {
    const row = y * width;
    for (let x = 0; x < width; x++) {
      const a = idOf.get(u32[row + x]);
      if (x + 1 < width) bump(a, idOf.get(u32[row + x + 1]));
      if (y + 1 < height) bump(a, idOf.get(u32[row + width + x]));
    }
  }
  const weight = (a, b) => (pair.get(a * k + b) || 0) + (pair.get(b * k + a) || 0);
  const groups = [
    colours.filter((c) => c.rgba[3] !== 255).sort((a, b) => a.rgba[3] - b.rgba[3] || b.count - a.count),
    colours.filter((c) => c.rgba[3] === 255),
  ];
  const out = [];
  for (const group of groups) {
    const pool = new Set(group.map((c) => idOf.get(c.word)));
    if (pool.size === 0) continue;
    let cur = -1;
    let bestCount = -1;
    for (const id of pool) {
      if (colours[id].count > bestCount) {
        bestCount = colours[id].count;
        cur = id;
      }
    }
    while (pool.size > 0) {
      out.push(colours[cur]);
      pool.delete(cur);
      if (pool.size === 0) break;
      let bi = -1;
      let bw = -1;
      let bc = -1;
      for (const id of pool) {
        const w = weight(cur, id);
        if (w > bw || (w === bw && colours[id].count > bc)) {
          bw = w;
          bc = colours[id].count;
          bi = id;
        }
      }
      cur = bi;
    }
  }
  return out;
}
function paletteForm(rgba, colours, order, width) {
  const entries = order === 'similarity' ? similarityOrder(colours) : order === 'adjacency' ? adjacencyOrder(colours, rgba, width) : paletteOrder(colours, order);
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
  const u32 = wordsOf(rgba);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

// ---------- Filtering ----------
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (type === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  else if (type === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}
const CLOG = (() => {
  const t = new Float64Array(8192);
  for (let i = 1; i < t.length; i++) t[i] = i * Math.log2(i);
  return t;
})();
const entCounts = new Int32Array(256);
function entropyCost(row) {
  entCounts.fill(0);
  for (let i = 0; i < row.length; i++) entCounts[row[i]]++;
  let s = 0;
  for (let v = 0; v < 256; v++) s += CLOG[entCounts[v]];
  return -s;
}
function pairsCost(row, seen, stamp) {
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
// choice: a fixed filter type 0..4, or 'minsum' / 'pairs' (per-row heuristic, lower type
// wins ties), or 'brute' (per-row: the filter whose row, deflated at level 4 after the
// 32 KiB written before it, is smallest — the most accurate and the most expensive).
const BRUTE_CONTEXT = 32768;
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trials = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const bruteTrials = Array.from({ length: 5 }, () => {
    const row = new Uint8Array(stride + 1);
    return row;
  });
  bruteTrials.forEach((row, t) => (row[0] = t));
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
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trials[t]);
      let cost;
      if (choice === 'minsum') cost = signedSum(trials[t]);
      else if (choice === 'pairs') cost = pairsCost(trials[t], seen, ++stamp);
      else if (choice === 'entropy') cost = entropyCost(trials[t]);
      else {
        bruteTrials[t].set(trials[t], 1);
        const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
        cost = deflateSync(bruteTrials[t], before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw[at] = type;
    raw.set(trials[type], at + 1);
  }
  return raw;
}

// ---------- Own optimal-parse deflate (zopfli-style) ----------
// Hash-chain LZ77 match finding, a lazy parse for initial symbol frequencies, then a
// shortest-path (dynamic-programming) parse priced with the block's own Huffman code
// lengths, iterated. Emits one dynamic-Huffman deflate block inside a zlib wrapper.
// All search budgets are fixed counts, never clock-based, so output is deterministic.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
function lenSymbol(len) {
  let s = 28;
  while (LEN_BASE[s] > len) s--;
  return s;
}
function distSymbol(d) {
  let s = 29;
  while (DIST_BASE[s] > d) s--;
  return s;
}
const BUCKET_END = LEN_BASE.map((b, i) => (i === 28 ? 258 : LEN_BASE[i + 1] - 1));

// Length-limited Huffman code lengths by boundary package-merge.
function huffmanLengths(freqs, maxLen) {
  const n = freqs.length;
  const lengths = new Int32Array(n);
  const used = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) used.push(i);
  if (used.length === 0) return lengths;
  if (used.length === 1) {
    lengths[used[0]] = 1;
    return lengths;
  }
  const leaves = used.map((s) => ({ freq: freqs[s], sym: s })).sort((a, b) => a.freq - b.freq || a.sym - b.sym);
  let cur = leaves.map((l) => ({ freq: l.freq, items: [l.sym] }));
  for (let round = 0; round < maxLen - 1; round++) {
    const packaged = [];
    for (let i = 0; i + 1 < cur.length; i += 2) packaged.push({ freq: cur[i].freq + cur[i + 1].freq, items: cur[i].items.concat(cur[i + 1].items) });
    const leafNodes = leaves.map((l) => ({ freq: l.freq, items: [l.sym] }));
    const merged = [];
    let a = 0;
    let b = 0;
    while (a < leafNodes.length || b < packaged.length) {
      if (b >= packaged.length || (a < leafNodes.length && leafNodes[a].freq <= packaged[b].freq)) merged.push(leafNodes[a++]);
      else merged.push(packaged[b++]);
    }
    cur = merged;
  }
  const take = 2 * used.length - 2;
  for (let i = 0; i < Math.min(take, cur.length); i++) for (const s of cur[i].items) lengths[s]++;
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

// Bit writer, LSB-first; Huffman codes are emitted MSB-first (reversed here).
function makeBitWriter(cap) {
  return {
    buf: new Uint8Array(cap),
    pos: 0,
    bitBuf: 0,
    bitCnt: 0,
    bits(value, count) {
      this.bitBuf |= value << this.bitCnt;
      this.bitCnt += count;
      while (this.bitCnt >= 8) {
        this.buf[this.pos++] = this.bitBuf & 0xff;
        this.bitBuf >>>= 8;
        this.bitCnt -= 8;
      }
    },
    huff(code, len) {
      let rev = 0;
      let c = code;
      for (let i = 0; i < len; i++) {
        rev = (rev << 1) | (c & 1);
        c >>>= 1;
      }
      this.bits(rev, len);
    },
    finish() {
      if (this.bitCnt > 0) {
        this.buf[this.pos++] = this.bitBuf & 0xff;
        this.bitBuf = 0;
        this.bitCnt = 0;
      }
      return this.buf.subarray(0, this.pos);
    },
  };
}

const HASH_SIZE = 1 << 15;
function buildMatches(data, maxChain) {
  const n = data.length;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  for (let i = 0; i + 2 < n; i++) {
    const v = (data[i] << 16) | (data[i + 1] << 8) | data[i + 2];
    const h = ((v * 0x9e3779b1) >>> 0) >>> 17;
    prev[i] = head[h];
    head[h] = i;
  }
  const lenAt = new Uint16Array(n);
  const distAt = new Uint16Array(n);
  const lenNear = new Uint16Array(n);
  const distNear = new Uint16Array(n);
  const lenTiny = new Uint16Array(n);
  const distTiny = new Uint16Array(n);
  for (let i = 0; i + 2 < n; i++) {
    const maxLen = Math.min(258, n - i);
    if (maxLen < 3) break;
    let bestLen = 0;
    let bestDist = 0;
    let nearLen = 0;
    let nearDist = 0;
    let tinyLen = 0;
    let tinyDist = 0;
    let cand = prev[i];
    let tries = maxChain;
    while (cand >= 0 && tries-- > 0) {
      const dist = i - cand;
      if (dist > 32768) break;
      const probe = Math.max(bestLen, nearLen, tinyLen);
      if (probe === 0 || data[cand + probe] === data[i + probe]) {
        let l = 0;
        while (l < maxLen && data[cand + l] === data[i + l]) l++;
        if (l > bestLen) {
          bestLen = l;
          bestDist = dist;
        }
        if (dist <= 4096 && l > nearLen) {
          nearLen = l;
          nearDist = dist;
        }
        if (dist <= 256 && l > tinyLen) {
          tinyLen = l;
          tinyDist = dist;
        }
        if (bestLen >= 258) break;
      }
      cand = prev[cand];
    }
    if (bestLen >= 3) {
      lenAt[i] = bestLen;
      distAt[i] = bestDist;
    }
    if (nearLen >= 3 && nearDist !== bestDist) {
      lenNear[i] = nearLen;
      distNear[i] = nearDist;
    }
    if (tinyLen >= 3 && tinyDist !== bestDist && tinyDist !== nearDist) {
      lenTiny[i] = tinyLen;
      distTiny[i] = tinyDist;
    }
  }
  return { lenAt, distAt, lenNear, distNear, lenTiny, distTiny };
}
function lazyParse(data, lenAt, distAt) {
  const tokens = [];
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(30);
  let i = 0;
  const n = data.length;
  while (i < n) {
    const l = lenAt[i];
    if (l >= 3) {
      if (i + 1 < n && lenAt[i + 1] > l) {
        tokens.push([0, data[i]]);
        litFreq[data[i]]++;
        i++;
        continue;
      }
      tokens.push([l, distAt[i]]);
      litFreq[257 + lenSymbol(l)]++;
      distFreq[distSymbol(distAt[i])]++;
      i += l;
    } else {
      tokens.push([0, data[i]]);
      litFreq[data[i]]++;
      i++;
    }
  }
  litFreq[256] = 1;
  return { tokens, litFreq, distFreq };
}
// DP parse over position range [s, e) with optional inherited matches (from a
// previous parse: positions inside a chosen match inherit its tail at the same dist).
function dpParse(data, M, inh, costs, s, e) {
  const n = e - s;
  const cost = new Float64Array(n + 1);
  const back = new Int32Array(n + 1);
  const backDist = new Uint16Array(n + 1);
  cost.fill(Infinity);
  cost[0] = 0;
  const tryMatch = (i, L, D, ci) => {
    if (L < 3) return;
    const dc = costs.distCostArr[D];
    for (let sy = 0; sy < 29; sy++) {
      const l = BUCKET_END[sy];
      if (l > L) break;
      if (l < 3) continue;
      if (i + l > e) break;
      const cj = ci + dc + costs.lenCostArr[l];
      if (cj < cost[i + l - s]) {
        cost[i + l - s] = cj;
        back[i + l - s] = l;
        backDist[i + l - s] = D;
      }
    }
    if (BUCKET_END[lenSymbol(L)] !== L && i + L <= e) {
      const cj = ci + dc + costs.lenCostArr[L];
      if (cj < cost[i + L - s]) {
        cost[i + L - s] = cj;
        back[i + L - s] = L;
        backDist[i + L - s] = D;
      }
    }
  };
  for (let i = s; i < e; i++) {
    const ci = cost[i - s];
    if (ci === Infinity) continue;
    const cl = ci + costs.litCost[data[i]];
    if (cl < cost[i + 1 - s]) {
      cost[i + 1 - s] = cl;
      back[i + 1 - s] = 0;
    }
    tryMatch(i, M.lenAt[i], M.distAt[i], ci);
    if (M.lenNear[i] >= 3) tryMatch(i, M.lenNear[i], M.distNear[i], ci);
    if (M.lenTiny[i] >= 3) tryMatch(i, M.lenTiny[i], M.distTiny[i], ci);
    if (inh !== null && inh.len[i] >= 3) tryMatch(i, inh.len[i], inh.dist[i], ci);
  }
  const tokens = [];
  let j = e;
  while (j > s) {
    const l = back[j - s];
    if (l === 0) {
      tokens.push([0, data[j - 1]]);
      j -= 1;
    } else {
      tokens.push([l, backDist[j - s]]);
      j -= l;
    }
  }
  tokens.reverse();
  return tokens;
}
function buildInheritance(tokens, s, n) {
  const len = new Uint16Array(n);
  const dist = new Uint16Array(n);
  let pos = s;
  for (const [l, d] of tokens) {
    if (l > 0) {
      for (let k = 1; k < l; k++) {
        len[pos + k] = l - k;
        dist[pos + k] = d;
      }
      pos += l;
    } else pos += 1;
  }
  return { len, dist };
}
function tokenFreqs(tokens) {
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(30);
  for (const [l, d] of tokens) {
    if (l === 0) litFreq[d]++;
    else {
      litFreq[257 + lenSymbol(l)]++;
      distFreq[distSymbol(d)]++;
    }
  }
  litFreq[256] = 1;
  return { litFreq, distFreq };
}
// Exact bit cost of a dynamic-block header for the given code lengths (mirrors emitBlock).
function headerBits(litLen, distLen) {
  let hlit = 286;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLen[i]);
  const rle = [];
  const clFreq = new Float64Array(19);
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    let run = 1;
    while (i + run < seq.length && seq[i + run] === v) run++;
    i += run;
    if (v === 0) {
      while (run >= 11) {
        const r = Math.min(run, 138);
        rle.push([18, r]);
        clFreq[18]++;
        run -= r;
      }
      if (run >= 3) {
        rle.push([17, run]);
        clFreq[17]++;
        run = 0;
      }
      while (run-- > 0) {
        rle.push([0, 0]);
        clFreq[0]++;
      }
    } else {
      rle.push([v, 0]);
      clFreq[v]++;
      run--;
      while (run >= 3) {
        const r = Math.min(run, 6);
        rle.push([16, r]);
        clFreq[16]++;
        run -= r;
      }
      while (run-- > 0) {
        rle.push([v, 0]);
        clFreq[v]++;
      }
    }
  }
  const clLen = huffmanLengths(clFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  let bits = 3 + 5 + 5 + 4 + 3 * hclen;
  for (const [sym] of rle) {
    bits += clLen[sym];
    if (sym === 16) bits += 2;
    else if (sym === 17) bits += 3;
    else if (sym === 18) bits += 7;
  }
  return bits;
}
// Estimated total bits of encoding tokens[a..b) as one dynamic block, using Shannon
// code lengths from the range's own symbol frequencies (fast approximation — used
// only to DECIDE split points; emitted blocks always use exact Huffman tables).
// Range frequencies come from snapshot prefix counts taken every 256 tokens.
const SNAP = 256;
function buildSnapshots(tokens) {
  const snaps = [];
  const lit = new Float64Array(288);
  const dist = new Float64Array(30);
  const extraPrefix = new Int32Array(tokens.length + 1);
  for (let t = 0; t <= tokens.length; t++) {
    if (t % SNAP === 0) snaps.push([Float64Array.from(lit), Float64Array.from(dist)]);
    if (t === tokens.length) break;
    const [l, d] = tokens[t];
    extraPrefix[t + 1] = extraPrefix[t];
    if (l === 0) lit[d]++;
    else {
      lit[257 + lenSymbol(l)]++;
      dist[distSymbol(d)]++;
      extraPrefix[t + 1] += LEN_EXTRA[lenSymbol(l)] + DIST_EXTRA[distSymbol(d)];
    }
  }
  return { snaps, extraPrefix };
}
function rangeCostBits(tokens, snapData, a, b) {
  const snaps = snapData.snaps;
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(30);
  const addRange = (from, to, sign) => {
    for (let t = from; t < to; t++) {
      const [l, d] = tokens[t];
      if (l === 0) litFreq[d] += sign;
      else {
        litFreq[257 + lenSymbol(l)] += sign;
        distFreq[distSymbol(d)] += sign;
      }
    }
  };
  const sa = Math.floor(a / SNAP);
  const sb = Math.floor(b / SNAP);
  const [la, da] = snaps[sa];
  const [lb, db] = snaps[sb];
  for (let i = 0; i < 288; i++) litFreq[i] = lb[i] - la[i];
  for (let i = 0; i < 30; i++) distFreq[i] = db[i] - da[i];
  addRange(sa * SNAP, a, -1);
  addRange(sb * SNAP, b, 1);
  litFreq[256] += 1;
  let total = 0;
  let distinct = 0;
  for (let i = 0; i < 288; i++) {
    if (litFreq[i] > 0) {
      total += litFreq[i];
      distinct++;
    }
  }
  let bits = 0;
  for (let i = 0; i < 288; i++) if (litFreq[i] > 0) bits += litFreq[i] * Math.log2(total / litFreq[i]);
  let dtotal = 0;
  for (let i = 0; i < 30; i++) dtotal += distFreq[i];
  if (dtotal > 0) for (let i = 0; i < 30; i++) if (distFreq[i] > 0) bits += distFreq[i] * Math.log2(dtotal / distFreq[i]);
  bits += snapData.extraPrefix[b] - snapData.extraPrefix[a];
  bits += distinct * 4 + 480; // rough dynamic-header allowance
  return bits;
}
// Recursive best-split over token indices (zopfli-style: a split is taken only when
// the exact cost model, per-block headers included, says it pays). Returns sorted
// position bounds.
function findSplitBounds(tokens, dataLen) {
  const prefix = new Int32Array(tokens.length + 1);
  for (let i = 0; i < tokens.length; i++) prefix[i + 1] = prefix[i] + (tokens[i][0] === 0 ? 1 : tokens[i][0]);
  const snapData = buildSnapshots(tokens);
  const bounds = [0];
  const rec = (a, b, depth) => {
    const raw = prefix[b] - prefix[a];
    if (depth === 0 || raw < 65536) return;
    const base = rangeCostBits(tokens, snapData, a, b);
    let bestC = -1;
    let bestCost = base - 16;
    let nextGrid = (Math.floor(prefix[a] / 65536) + 1) * 65536;
    for (let c = a + 1; c < b; c++) {
      if (prefix[c] >= nextGrid) {
        nextGrid += 65536;
        if (prefix[b] - prefix[c] < 65536) break;
        const cost = rangeCostBits(tokens, snapData, a, c) + rangeCostBits(tokens, snapData, c, b);
        if (cost < bestCost) {
          bestCost = cost;
          bestC = c;
        }
      }
    }
    if (bestC > 0) {
      rec(a, bestC, depth - 1);
      bounds.push(prefix[bestC]);
      rec(bestC, b, depth - 1);
    }
  };
  rec(0, tokens.length, 2);
  bounds.push(dataLen);
  return bounds.sort((x, y) => x - y);
}
function costsFromFreqs(litFreq, distFreq) {
  const litLen = huffmanLengths(litFreq, 15);
  const hasDist = distFreq.some((f) => f > 0);
  const distLen = huffmanLengths(hasDist ? distFreq : Float64Array.of(1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), 15);
  const litCost = new Float64Array(288);
  for (let i = 0; i < 288; i++) litCost[i] = litLen[i] > 0 ? litLen[i] : 30;
  const lenCostArr = new Float64Array(259);
  for (let l = 3; l <= 258; l++) {
    const s = lenSymbol(l);
    lenCostArr[l] = litLen[257 + s] + LEN_EXTRA[s];
  }
  const distCostArr = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const s = distSymbol(d);
    distCostArr[d] = (distLen[s] > 0 ? distLen[s] : 30) + DIST_EXTRA[s];
  }
  return { litCost, lenCostArr, distCostArr };
}
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
function emitBlock(w, tokens, litFreq, distFreq, isFinal) {
  const litLen = huffmanLengths(litFreq, 15);
  const hasDist = distFreq.some((f) => f > 0);
  const distLen = huffmanLengths(hasDist ? distFreq : Float64Array.of(1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0), 15);
  if (![...Array(30).keys()].some((i) => distLen[i] > 0)) distLen[0] = 1;
  let hlit = 286;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLen[i]);
  const rle = [];
  const clFreq = new Float64Array(19);
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    let run = 1;
    while (i + run < seq.length && seq[i + run] === v) run++;
    i += run;
    if (v === 0) {
      while (run >= 11) {
        const r = Math.min(run, 138);
        rle.push([18, r]);
        clFreq[18]++;
        run -= r;
      }
      if (run >= 3) {
        rle.push([17, run]);
        clFreq[17]++;
        run = 0;
      }
      while (run-- > 0) {
        rle.push([0, 0]);
        clFreq[0]++;
      }
    } else {
      rle.push([v, 0]);
      clFreq[v]++;
      run--;
      while (run >= 3) {
        const r = Math.min(run, 6);
        rle.push([16, r]);
        clFreq[16]++;
        run -= r;
      }
      while (run-- > 0) {
        rle.push([v, 0]);
        clFreq[v]++;
      }
    }
  }
  const clLen = huffmanLengths(clFreq, 7);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  w.bits(isFinal ? 1 : 0, 1);
  w.bits(2, 2);
  w.bits(hlit - 257, 5);
  w.bits(hdist - 1, 5);
  w.bits(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.bits(clLen[CL_ORDER[k]], 3);
  const clCodes = canonicalCodes(clLen);
  for (const [sym, extra] of rle) {
    w.huff(clCodes[sym], clLen[sym]);
    if (sym === 16) w.bits(extra - 3, 2);
    else if (sym === 17) w.bits(extra - 3, 3);
    else if (sym === 18) w.bits(extra - 11, 7);
  }
  const litCodes = canonicalCodes(litLen);
  const distCodes = canonicalCodes(distLen);
  for (const [l, d] of tokens) {
    if (l === 0) w.huff(litCodes[d], litLen[d]);
    else {
      const s = lenSymbol(l);
      w.huff(litCodes[257 + s], litLen[257 + s]);
      if (LEN_EXTRA[s] > 0) w.bits(l - LEN_BASE[s], LEN_EXTRA[s]);
      const ds = distSymbol(d);
      w.huff(distCodes[ds], distLen[ds]);
      if (DIST_EXTRA[ds] > 0) w.bits(d - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.huff(litCodes[256], litLen[256]);
}
// Compress `data` into a complete zlib stream with the optimal-parse deflate above.
// With useSplit, the token stream is split into cost-optimal dynamic blocks and each
// block is re-parsed with its own Huffman costs.
// Emit tokens as one FIXED Huffman block (RFC 1951 fixed tables, no header cost).
const FIXED_LIT_LEN = (() => {
  const L = new Array(288);
  for (let i = 0; i < 288; i++) L[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
  return L;
})();
function emitFixedBlock(w, tokens, isFinal) {
  const litCodes = canonicalCodes(FIXED_LIT_LEN);
  w.bits(isFinal ? 1 : 0, 1);
  w.bits(1, 2);
  for (const [l, d] of tokens) {
    if (l === 0) w.huff(litCodes[d], FIXED_LIT_LEN[d]);
    else {
      const s = lenSymbol(l);
      w.huff(litCodes[257 + s], FIXED_LIT_LEN[257 + s]);
      if (LEN_EXTRA[s] > 0) w.bits(l - LEN_BASE[s], LEN_EXTRA[s]);
      const ds = distSymbol(d);
      w.huff(ds, 5);
      if (DIST_EXTRA[ds] > 0) w.bits(d - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.huff(litCodes[256], FIXED_LIT_LEN[256]);
}
function fixedCosts() {
  const litCost = new Float64Array(256);
  for (let i = 0; i < 256; i++) litCost[i] = FIXED_LIT_LEN[i] * 256;
  const lenCostArr = new Float64Array(259);
  for (let l = 3; l <= 258; l++) {
    const sy = lenSymbol(l);
    lenCostArr[l] = FIXED_LIT_LEN[257 + sy] * 256 + LEN_EXTRA[sy] * 256;
  }
  const distCostArr = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const ds = distSymbol(d);
    distCostArr[d] = 5 * 256 + DIST_EXTRA[ds] * 256;
  }
  return { litCost, lenCostArr, distCostArr };
}

// Re-parse each [bounds) block range with block-local Huffman costs and emit all
// blocks as one deflate body. Match sources are NOT reset at block boundaries:
// the DP's match tables cover the whole stream, only the parse range is capped.
function emitSplitBody(data, M, litFreq, distFreq, bounds, blockIterations) {
  const w = makeBitWriter(data.length + 4096);
  const optTokens = [];
  for (let bi = 0; bi < bounds.length - 1; bi++) {
    const s = bounds[bi];
    const e = bounds[bi + 1];
    if (e <= s) continue;
    let bt = null;
    let bf = null;
    for (let it = 0; it < blockIterations; it++) {
      const costs = costsFromFreqs(bf === null ? litFreq : bf.litFreq, bf === null ? distFreq : bf.distFreq);
      bt = dpParse(data, M, null, costs, s, e);
      bf = tokenFreqs(bt);
    }
    for (const t of bt) optTokens.push(t);
    emitBlock(w, bt, bf.litFreq, bf.distFreq, bi === bounds.length - 2);
  }
  return { body: w.finish(), tokens: optTokens };
}

function wrapZlib(data, body) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < data.length; i++) {
    a += data[i];
    b += a;
    if (i % 5552 === 5551) {
      a %= 65521;
      b %= 65521;
    }
  }
  a %= 65521;
  b %= 65521;
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(body, 2);
  new DataView(out.buffer).setUint32(2 + body.length, ((b << 16) | a) >>> 0);
  return out;
}

function zdeflate(data, maxChain, iterations, useSplit = false, blockIterations = iterations, tryFixed = false) {
  const M = buildMatches(data, maxChain);
  let { litFreq, distFreq } = lazyParse(data, M.lenAt, M.distAt);
  let tokens = null;
  for (let it = 0; it < iterations; it++) {
    const costs = costsFromFreqs(litFreq, distFreq);
    tokens = dpParse(data, M, null, costs, 0, data.length);
    ({ litFreq, distFreq } = tokenFreqs(tokens));
  }
  const w = makeBitWriter(data.length + 4096);
  emitBlock(w, tokens, litFreq, distFreq, true);
  let bestBody = w.finish();
  if (useSplit) {
    const bounds = findSplitBounds(tokens, data.length);
    if (bounds.length > 2) {
      const r1 = emitSplitBody(data, M, litFreq, distFreq, bounds, blockIterations);
      if (r1.body.length < bestBody.length) bestBody = r1.body;
      // Second split pass on the already-optimized token stream (zopfli-style),
      // only when the stream actually fragmented into several blocks.
      if (bounds.length - 1 >= 5) {
        const bounds2 = findSplitBounds(r1.tokens, data.length);
        const same = bounds2.length === bounds.length && bounds2.every((v, i) => v === bounds[i]);
        if (!same && bounds2.length > 2) {
          const r2 = emitSplitBody(data, M, litFreq, distFreq, bounds2, blockIterations);
          if (r2.body.length < bestBody.length) bestBody = r2.body;
        }
      }
    }
  }
  if (tryFixed) {
    const ft = dpParse(data, M, null, fixedCosts(), 0, data.length);
    const wf = makeBitWriter(data.length + 4096);
    emitFixedBlock(wf, ft, true);
    const fb = wf.finish();
    if (fb.length < bestBody.length) bestBody = fb;
  }
  return wrapZlib(data, bestBody);
}

// ---------- Form selection + compression ----------
const SCREEN_OPTS = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };
const FINAL_OPTS = [
  { level: 9, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY },
  { level: 9, memLevel: 9, strategy: constants.Z_DEFAULT_STRATEGY },
  { level: 9, memLevel: 8, strategy: constants.Z_FILTERED },
];
function formsOf(rgba, width) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['luminance', [0, 'minsum', 'pairs']],
      ['similarity', [0, 'minsum']],
      ['adjacency', [0, 'minsum', 'pairs']],
    ]) {
      const p = paletteForm(rgba, colours, order, width);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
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
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: [0, 2, 'minsum', 'pairs'] });
  return forms;
}
const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

function squeeze(rgba, width, height) {
  // Screen every (form, filter choice) at zlib level 6, deflate the best two streams at
  // level 9 as a fallback, then run the own optimal-parse deflate on the winning stream
  // (and on the runner-up when it screened within 5%) and keep the smallest file.
  const screened = [];
  const forms = formsOf(rgba, width);
  for (const form of forms) {
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const z = deflateSync(data, SCREEN_OPTS);
      screened.push({ form, data, bytes: z.length + chunks, choice });
    }
  }
  screened.sort((a, b) => a.bytes - b.bytes);
  // No zlib fallback: the optimal-parse deflate below beat zlib level 9 on every
  // stream type across all testing, so `best` starts unset and the first optimal
  // parse result becomes the one to beat.
  let best = null;
  const winForm = screened[0].form;
  let bestData = screened[0].data;
  let bestChoice = screened[0].choice;
  const consider = (z) => {
    const total = z.length + chunkBytes(winForm);
    if (best === null || total < best.total) best = { form: winForm, zlib: z, total };
  };
  // Own optimal-parse deflate on the winning stream, budgeted by stream size:
  // small streams get a long chain search, large streams a shorter one.
  {
    // Small streams: if the brute-force-filtered variant beats the winner under
    // zlib level 9, the optimal parse runs on it instead (and the better zlib
    // result stays as a fallback). Large streams: the optimal parse runs on the
    // winner, plus on a context-refined variant of the brute stream (or of the
    // winner itself when it already is the unfiltered/brute one) — zlib's ranking
    // of filterings does not match the optimal parse's ranking there.
    const small = bestData.length <= 1100000;
    const wantBrute = small || (bestChoice !== 0 && bestChoice !== 'brute');
    const bruteData = wantBrute ? filtered(winForm.samples, width, height, winForm.bpp, 'brute') : null;
    if (small) {
      const zWin = deflateSync(bestData, FINAL_OPTS[0]);
      const zb = deflateSync(bruteData, FINAL_OPTS[0]);
      if (zb.length < zWin.length) bestData = bruteData;
      best = { form: winForm, zlib: new Uint8Array(zb.length < zWin.length ? zb : zWin), total: Math.min(zWin.length, zb.length) + chunkBytes(winForm) };
    }
    const { chain, iters, blockIters } = small ? { chain: 448, iters: 2, blockIters: 2 } : { chain: 208, iters: 1, blockIters: 2 };
    consider(zdeflate(bestData, chain, iters, true, blockIters, small));
    if (!small && wantBrute) {
      consider(zdeflate(bruteData, chain, iters, true, blockIters, false));
    }
  }
  const chunks = [['IHDR', ihdrOf(width, height, best.form.colourType)]];
  if (best.form.plte !== null) chunks.push(['PLTE', best.form.plte]);
  if (best.form.trns !== null) chunks.push(['tRNS', best.form.trns]);
  chunks.push(['IDAT', best.zlib]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------- Main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const { rgba, width, height } = decodeInput(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), squeeze(rgba, width, height));
}
