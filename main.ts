// PNG squeeze entry: lossless re-encode of each 1280x720 RGBA screenshot as the smallest PNG we can
// write in the time budget. Colour-type/palette reduction, per-row filter search screened by zlib,
// and an optimal-parse deflate (LZ77 match frontier + DP parse with iterated Huffman costs + block
// splitting). Deterministic: work is budgeted by input size, never by the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

// ---------- PNG codec ----------
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) { let c = n; for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1; t[n] = c; }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const v = new DataView(out.buffer);
  v.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  v.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}
function ihdr(width, height, colourType) {
  const d = new Uint8Array(13); const v = new DataView(d.buffer);
  v.setUint32(0, width); v.setUint32(4, height); d[8] = 8; d[9] = colourType;
  return d;
}
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
}
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8, header = null, palette = null, trns = null; const idat = [];
  while (at < bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') header = { width: view.getUint32(at - len - 12 + 8), height: 0, colourType: data[9] };
    else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
  }
  // re-read header fields directly (width/height from first chunk data)
  const hv = new DataView(bytes.buffer, bytes.byteOffset + 16, 13);
  const width = hv.getUint32(0), height = hv.getUint32(4), colourType = bytes[25];
  const bpp = CHANNELS[colourType], stride = width * bpp;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)], src = y * (stride + 1) + 1, o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    else for (let i = 0; i < stride; i++) {
      const a = i >= bpp ? samples[o + i - bpp] : 0, b = y > 0 ? samples[p + i] : 0, c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
      samples[o + i] = raw[src + i] + paeth(a, b, c);
    }
  }
  const n = width * height, rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) { const g = samples[i]; rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = g === key ? 0 : 255; }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) { const g = samples[s]; rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = samples[s + 1]; }
  } else {
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const ix = samples[i];
      rgba[d] = palette[ix * 3]; rgba[d + 1] = palette[ix * 3 + 1]; rgba[d + 2] = palette[ix * 3 + 2];
      rgba[d + 3] = trns !== null && ix < trns.length ? trns[ix] : 255;
    }
  }
  return { rgba, width, height };
}

// ---------- image analysis & forms ----------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map(); let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const k = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
      const c = counts.get(k);
      if (c === undefined) { if (counts.size === 256) many = true; else counts.set(k, { rgba: [rgba[d], rgba[d + 1], rgba[d + 2], rgba[d + 3]], count: 1, first: i }); }
      else c.count++;
    }
  }
  return { opaque, grey, colours: many ? null : [...counts.values()] };
}
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v; else if (key !== v) return null;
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
const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
function paletteForm(rgba, width, colours, order) {
  const idxOf = new Map(colours.map((c, i) => [c, i]));
  const transparent = colours.filter((c) => c.rgba[3] !== 255).sort((x, y) => x.rgba[3] - y.rgba[3] || y.count - x.count);
  const opaque = colours.filter((c) => c.rgba[3] === 255);
  let rest;
  if (order === 'count') rest = [...opaque].sort((x, y) => y.count - x.count || lum(x) - lum(y));
  else if (order === 'luminance') rest = [...opaque].sort((x, y) => lum(x) - lum(y) || y.count - x.count);
  else if (order === 'first') rest = [...opaque].sort((x, y) => x.first - y.first);
  else if (order === 'value') rest = [...opaque].sort((x, y) => ((x.rgba[0] << 16) | (x.rgba[1] << 8) | x.rgba[2]) - ((y.rgba[0] << 16) | (y.rgba[1] << 8) | y.rgba[2]));
  else if (order === 'morton') {
    const morton = (c) => { let m = 0; for (let b = 7; b >= 0; b--) { m = (m << 3) | (((c.rgba[0] >> b) & 1) << 2) | (((c.rgba[1] >> b) & 1) << 1) | ((c.rgba[2] >> b) & 1); } return m; };
    rest = [...opaque].sort((x, y) => morton(x) - morton(y));
  }
  else {
    // adjacency chain: neighbours in the image should sit near each other in the palette
    const n = rgba.length >>> 2;
    const wordIdx = new Int32Array(n);
    const keyOf = (d) => (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
    const byKey = new Map(colours.map((c) => [((c.rgba[0] << 24) | (c.rgba[1] << 16) | (c.rgba[2] << 8) | c.rgba[3]), idxOf.get(c)]));
    for (let i = 0, d = 0; i < n; i++, d += 4) wordIdx[i] = byKey.get(keyOf(d));
    const adj = colours.map(() => new Map());
    const addAdj = (a, b) => { if (a !== b) adj[a].set(b, (adj[a].get(b) || 0) + 1); };
    for (let y = 0; y < rgba.length / 4 / width; y++) {
      for (let x = 0; x < width; x++) {
        const i = y * width + x;
        if (x + 1 < width) { addAdj(wordIdx[i], wordIdx[i + 1]); addAdj(wordIdx[i + 1], wordIdx[i]); }
        if (i + width < n) { addAdj(wordIdx[i], wordIdx[i + width]); addAdj(wordIdx[i + width], wordIdx[i]); }
      }
    }
    const placed = new Set(transparent.map((c) => idxOf.get(c)));
    rest = [];
    let last = -1;
    const remaining = new Set(opaque.map((c) => idxOf.get(c)));
    while (remaining.size > 0) {
      let bestC = null, bestScore = -1;
      for (const ci of remaining) {
        let score = colours[ci].count * 0.001;
        if (last >= 0) score += (adj[last].get(ci) || 0) * 4;
        for (const p of placed) score += adj[p].get(ci) || 0;
        if (score > bestScore) { bestScore = score; bestC = ci; }
      }
      rest.push(colours[bestC]); placed.add(bestC); remaining.delete(bestC); last = bestC;
    }
  }
  const entries = [...transparent, ...rest];
  const index = new Map(entries.map((c, i) => [((c.rgba[0] << 24) | (c.rgba[1] << 16) | (c.rgba[2] << 8) | c.rgba[3]), i]));
  const plte = new Uint8Array(entries.length * 3);
  let tCount = 0;
  entries.forEach((c, i) => { plte[i * 3] = c.rgba[0]; plte[i * 3 + 1] = c.rgba[1]; plte[i * 3 + 2] = c.rgba[2]; if (c.rgba[3] !== 255) tCount = i + 1; });
  const trns = tCount === 0 ? null : Uint8Array.from(entries.slice(0, tCount), (c) => c.rgba[3]);
  const n = rgba.length >>> 2, indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) indices[i] = index.get((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]);
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}
function formsOf(rgba, width) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const order of ['count', 'luminance', 'first', 'adjacency', 'value', 'morton']) forms.push({ ...paletteForm(rgba, width, colours, order), palette: true });
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) { ct = opaque || key !== null ? 0 : 4; if (key !== null) trns = Uint8Array.of(0, key); }
  else { ct = opaque || key !== null ? 2 : 6; if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff); }
  forms.push({ colourType: ct, bpp: CHANNELS[ct], samples: samplesOf(rgba, ct), plte: null, trns, palette: false });
  return forms;
}

// ---------- filters ----------
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (type === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  else if (type === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  else for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0, b = prev === null ? 0 : prev[i], c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    out[i] = cur[i] - paeth(a, b, c);
  }
}
function signedSum(row) { let s = 0; for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; } return s; }
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp, raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, () => new Uint8Array(stride));
  const seen = new Uint32Array(65536); let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t]);
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t]);
      else if (choice === 'entropy') {
        const hist = new Int32Array(256);
        for (let i = 0; i < stride; i++) hist[trial[t][i]]++;
        cost = 0;
        for (let i = 0; i < 256; i++) if (hist[i] > 0) cost -= hist[i] * Math.log2(hist[i] / stride);
      }
      else {
        cost = 0; stamp++;
        for (let i = 1; i < stride; i++) { const pair = (trial[t][i - 1] << 8) | trial[t][i]; if (seen[pair] !== stamp) { seen[pair] = stamp; cost++; } }
      }
      if (cost < best) { best = cost; type = t; }
    }
    raw[at] = type; raw.set(trial[type], at + 1);
  }
  return raw;
}
function bruteFiltered(samples, width, height, bpp) {
  const stride = width * bpp, raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => { const r = new Uint8Array(stride + 1); r[0] = t; return r; });
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    const before = raw.subarray(Math.max(0, at - 32768), at);
    let bt = 0, bc = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      const c = deflateSync(trial[t], before.length ? { level: 2, memLevel: 9, dictionary: before } : { level: 2, memLevel: 9 }).length;
      if (c < bc) { bc = c; bt = t; }
    }
    raw.set(trial[bt], at);
  }
  return raw;
}

function msadFiltered(samples, width, height, bpp) {
  const stride = width * bpp;
  const out = new Uint8Array(height * (stride + 1));
  const row = new Uint8Array(stride);
  for (let y = 0; y < height; y++) {
    const base = y * stride, obase = y * (stride + 1);
    let bestF = 0, bestScore = Infinity;
    for (let f = 0; f <= 4; f++) {
      let score = 0;
      for (let x = 0; x < stride; x++) {
        const cur = samples[base + x];
        const a = x >= bpp ? samples[base + x - bpp] : 0;
        const b = y > 0 ? samples[base - stride + x] : 0;
        const c = x >= bpp && y > 0 ? samples[base - stride + x - bpp] : 0;
        let pred = 0;
        if (f === 1) pred = a; else if (f === 2) pred = b; else if (f === 3) pred = (a + b) >> 1; else if (f === 4) { const p = a + b - c, pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c); pred = pa <= pb && pa <= pc ? a : pb <= pc ? b : c; }
        const v = (cur - pred) & 255;
        score += v < 128 ? v : 256 - v;
        if (score >= bestScore) break;
      }
      if (score < bestScore) { bestScore = score; bestF = f; }
    }
    out[obase] = bestF;
    for (let x = 0; x < stride; x++) {
      const cur = samples[base + x];
      const a = x >= bpp ? samples[base + x - bpp] : 0;
      const b = y > 0 ? samples[base - stride + x] : 0;
      const c = x >= bpp && y > 0 ? samples[base - stride + x - bpp] : 0;
      let pred = 0;
      if (bestF === 1) pred = a; else if (bestF === 2) pred = b; else if (bestF === 3) pred = (a + b) >> 1; else if (bestF === 4) { const p = a + b - c, pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c); pred = pa <= pb && pa <= pc ? a : pb <= pc ? b : c; }
      out[obase + 1 + x] = (cur - pred) & 255;
    }
  }
  return out;
}
function entropyFiltered(samples, width, height, bpp, refData) {
  const stride = width * bpp;
  const bf = new Float64Array(256); for (let i = 0; i < refData.length; i++) bf[refData[i]]++;
  const cost = new Float64Array(256);
  for (let i = 0; i < 256; i++) cost[i] = bf[i] > 0 ? -Math.log2(bf[i] / refData.length) : 12;
  const out = new Uint8Array(height * (stride + 1));
  for (let y = 0; y < height; y++) {
    const base = y * stride, obase = y * (stride + 1);
    let bestF = 0, bestScore = Infinity;
    for (let f = 0; f <= 4; f++) {
      let score = 0;
      for (let x = 0; x < stride; x++) {
        const cur = samples[base + x];
        const a = x >= bpp ? samples[base + x - bpp] : 0;
        const b = y > 0 ? samples[base - stride + x] : 0;
        const c = x >= bpp && y > 0 ? samples[base - stride + x - bpp] : 0;
        let pred = 0;
        if (f === 1) pred = a; else if (f === 2) pred = b; else if (f === 3) pred = (a + b) >> 1; else if (f === 4) { const p = a + b - c, pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c); pred = pa <= pb && pa <= pc ? a : pb <= pc ? b : c; }
        score += cost[(cur - pred) & 255];
        if (score >= bestScore) break;
      }
      if (score < bestScore) { bestScore = score; bestF = f; }
    }
    out[obase] = bestF;
    for (let x = 0; x < stride; x++) {
      const cur = samples[base + x];
      const a = x >= bpp ? samples[base + x - bpp] : 0;
      const b = y > 0 ? samples[base - stride + x] : 0;
      const c = x >= bpp && y > 0 ? samples[base - stride + x - bpp] : 0;
      let pred = 0;
      if (bestF === 1) pred = a; else if (bestF === 2) pred = b; else if (bestF === 3) pred = (a + b) >> 1; else if (bestF === 4) { const p = a + b - c, pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c); pred = pa <= pb && pa <= pc ? a : pb <= pc ? b : c; }
      out[obase + 1 + x] = (cur - pred) & 255;
    }
  }
  return out;
}
function brutePrevFiltered(samples, width, height, bpp) {
  const stride = width * bpp, rs = stride + 1, raw = new Uint8Array(height * rs);
  const trial = Array.from({ length: 5 }, (_, t) => { const r = new Uint8Array(rs); r[0] = t; return r; });
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * rs;
    const before = y === 0 ? raw.subarray(0, 0) : raw.subarray(at - rs, at);
    let bt = 0, bc = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      const c = deflateSync(trial[t], before.length ? { level: 4, memLevel: 9, dictionary: before } : { level: 4, memLevel: 9 }).length;
      if (c < bc) { bc = c; bt = t; }
    }
    raw.set(trial[bt], at);
  }
  return raw;
}

// ---------- optimal-parse deflate ----------
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_SYM = new Int16Array(259), LEN_XB = new Int16Array(259);
for (let s = 0; s < 29; s++) { const end = s < 28 ? LEN_BASE[s + 1] : 259; for (let l = LEN_BASE[s]; l < end; l++) { LEN_SYM[l] = 257 + s; LEN_XB[l] = LEN_EXTRA[s]; } }
const DIST_SYM = new Int16Array(32769), DIST_XB = new Int16Array(32769);
for (let s = 0; s < 30; s++) { const end = s < 29 ? DIST_BASE[s + 1] : 32769; for (let d = DIST_BASE[s]; d < end; d++) { DIST_SYM[d] = s; DIST_XB[d] = DIST_EXTRA[s]; } }
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
const BOUNDS = [35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const _clSyms = new Int32Array(288), _clNodeW = new Float64Array(288 * 17 + 8), _clNodeSym = new Int32Array(288 * 17 + 8), _clNodeL = new Int32Array(288 * 17 + 8), _clNodeR = new Int32Array(288 * 17 + 8), _clLeaves = new Int32Array(288), _clListA = new Int32Array(576), _clListB = new Int32Array(576), _clPacks = new Int32Array(288), _clStack = new Int32Array(288 * 17 + 8);
function codeLengths(freqs, maxBits) {
  const out = new Int32Array(freqs.length);
  let m = 0;
  for (let i = 0; i < freqs.length; i++) if (freqs[i] > 0) _clSyms[m++] = i;
  if (m === 0) return out;
  if (m === 1) { out[_clSyms[0]] = 1; return out; }
  // insertion sort syms by (freq, sym)
  for (let a = 1; a < m; a++) { const v = _clSyms[a]; let b = a - 1; while (b >= 0 && (freqs[_clSyms[b]] > freqs[v] || (freqs[_clSyms[b]] === freqs[v] && _clSyms[b] > v))) { _clSyms[b + 1] = _clSyms[b]; b--; } _clSyms[b + 1] = v; }
  let nodeCount = 0;
  for (let i = 0; i < m; i++) { _clNodeW[nodeCount] = freqs[_clSyms[i]]; _clNodeSym[nodeCount] = _clSyms[i]; _clLeaves[i] = nodeCount++; }
  let list = _clListA, listLen = m;
  for (let i = 0; i < m; i++) list[i] = _clLeaves[i];
  for (let round = 0; round < maxBits - 1; round++) {
    let pc = 0;
    for (let i = 0; i + 1 < listLen; i += 2) {
      _clNodeW[nodeCount] = _clNodeW[list[i]] + _clNodeW[list[i + 1]]; _clNodeL[nodeCount] = list[i]; _clNodeR[nodeCount] = list[i + 1]; _clNodeSym[nodeCount] = -1; _clPacks[pc++] = nodeCount++;
    }
    const merged = list === _clListA ? _clListB : _clListA;
    let a = 0, b = 0, k = 0;
    while (a < m || b < pc) {
      if (b >= pc || (a < m && _clNodeW[_clLeaves[a]] <= _clNodeW[_clPacks[b]])) merged[k++] = _clLeaves[a++];
      else merged[k++] = _clPacks[b++];
    }
    list = merged; listLen = k;
  }
  const take = 2 * (m - 1);
  for (let i = 0; i < take; i++) {
    let sp = 0; _clStack[sp++] = list[i];
    while (sp > 0) { const nd = _clStack[--sp]; if (_clNodeSym[nd] >= 0) out[_clNodeSym[nd]]++; else { _clStack[sp++] = _clNodeL[nd]; _clStack[sp++] = _clNodeR[nd]; } }
  }
  return out;
}
function buildMatches(data, maxChain, rowStride, cap32, cap128, bpp) {
  const n = data.length;
  const HSIZE = 1 << 20, HMASK = HSIZE - 1;
  const head = new Int32Array(HSIZE).fill(-1), prev = new Int32Array(n);
  const head3 = new Int32Array(65536).fill(-1), prev3 = new Int32Array(n);
  const buf = new ArrayBuffer(n + 8); const d = new Uint8Array(buf); d.set(data);
  const w = new Uint32Array(buf);
  const read32 = (o) => { const sh = (o & 3) * 8; return sh === 0 ? w[o >> 2] : ((w[o >> 2] >>> sh) | (w[(o >> 2) + 1] << (32 - sh))) >>> 0; };
  const matchLen = (c, i, maxLen) => {
    let l = 0;
    while (l + 4 <= maxLen) {
      const oc = c + l, oi = i + l;
      const sc = (oc & 3) * 8, si = (oi & 3) * 8;
      const wc = sc === 0 ? w[oc >> 2] : ((w[oc >> 2] >>> sc) | (w[(oc >> 2) + 1] << (32 - sc))) >>> 0;
      const wi = si === 0 ? w[oi >> 2] : ((w[oi >> 2] >>> si) | (w[(oi >> 2) + 1] << (32 - si))) >>> 0;
      const x = wc ^ wi;
      if (x === 0) { l += 4; continue; }
      l += (31 - Math.clz32(x & -x)) >> 3; break;
    }
    while (l < maxLen && d[c + l] === d[i + l]) l++;
    return l;
  };
  const fOff = new Int32Array(n + 1);
  let fCap = Math.max(1024, n * 2), fCount = 0;
  let fLenBuf = new Uint16Array(fCap), fDistBuf = new Int32Array(fCap);
  const fPush = (l, dd) => {
    if (fCount === fCap) { fCap *= 2; const nl = new Uint16Array(fCap); nl.set(fLenBuf); fLenBuf = nl; const nd = new Int32Array(fCap); nd.set(fDistBuf); fDistBuf = nd; }
    fLenBuf[fCount] = l; fDistBuf[fCount] = dd; fCount++;
  };
  let prevBestLen = 0, prevBestDist = 0;
  for (let i = 0; i < n; i++) {
    fOff[i] = fCount;
    let best = 0, bestDist = 0;
    const maxLen = Math.min(258, n - i);
    if (maxLen >= 3 && i + 3 < n) {
      const h4 = (Math.imul(read32(i), 0x9E3779B1) >>> 12) & HMASK;
      let c = head[h4]; let chain = prevBestLen >= 128 ? 32 : prevBestLen >= 32 ? 64 : maxChain;
      while (c >= 0 && chain-- > 0) {
        const dd = i - c; if (dd > 32768) break;
        if (best < maxLen && d[c + best] === d[i + best]) {
          const l = matchLen(c, i, maxLen);
          if (l > best) { best = l; bestDist = dd; fPush(l, dd); if (best >= maxLen) break; if (best >= 128) chain = Math.min(chain, cap128); else if (best >= 32) chain = Math.min(chain, cap32); }
        }
        c = prev[c];
      }
      prev[i] = head[h4]; head[h4] = i;
      if (best < 3) {
        const h3 = (Math.imul((d[i] << 16) ^ (d[i + 1] << 8) ^ d[i + 2], 0x9E3779B1) >>> 16) & 65535;
        let c3 = head3[h3]; let chain3 = 16;
        while (c3 >= 0 && chain3-- > 0) {
          const dd = i - c3; if (dd > 32768) break;
          if (d[c3] === d[i] && d[c3 + 1] === d[i + 1] && d[c3 + 2] === d[i + 2]) {
            const l = matchLen(c3, i, maxLen);
            if (l > best) { best = l; bestDist = dd; fPush(l, dd); if (l >= 3) break; }
          }
          c3 = prev3[c3];
        }
        prev3[i] = head3[h3]; head3[h3] = i;
      } else {
        const h3 = (Math.imul((d[i] << 16) ^ (d[i + 1] << 8) ^ d[i + 2], 0x9E3779B1) >>> 16) & 65535;
        prev3[i] = head3[h3]; head3[h3] = i;
      }
      if (best < maxLen) {
        if (prevBestLen > 3) {
          const sl = Math.min(prevBestLen - 1, maxLen);
          if (sl > best) { best = sl; bestDist = prevBestDist; fPush(sl, bestDist); }
        }
        if (best < maxLen && rowStride > 0) {
          for (const off of [rowStride, rowStride - bpp, rowStride + bpp, 2 * rowStride, 3 * rowStride, 4 * rowStride]) {
            const c = i - off; if (c < 0) continue;
            const dd = i - c;
            if (d[c] === d[i] && d[c + 1] === d[i + 1] && d[c + 2] === d[i + 2]) {
              const l = matchLen(c, i, maxLen);
              if (l >= 3) {
                let dominated = false;
                for (let k = fOff[i]; k < fCount; k++) if (fLenBuf[k] >= l && fDistBuf[k] <= dd) { dominated = true; break; }
                if (!dominated) fPush(l, dd);
                if (l > best) { best = l; bestDist = dd; }
                if (best >= maxLen) break;
              }
            }
          }
        }
      }
    }
    for (let a = fOff[i] + 1; a < fCount; a++) { const lv = fLenBuf[a], dd = fDistBuf[a]; let b = a - 1; while (b >= fOff[i] && fLenBuf[b] > lv) { fLenBuf[b + 1] = fLenBuf[b]; fDistBuf[b + 1] = fDistBuf[b]; b--; } fLenBuf[b + 1] = lv; fDistBuf[b + 1] = dd; }
    prevBestLen = best; prevBestDist = bestDist;
  }
  fOff[n] = fCount;
  return { fOff, fLen: fLenBuf.subarray(0, fCount), fDist: fDistBuf.subarray(0, fCount) };
}
function parseRange(data, matches, start, end, litCost, distCost, lenCap, distCostCache) {
  const n = end - start;
  const dp = new Int32Array(n + 1).fill(0x3fffffff); dp[0] = 0;
  const prevPos = new Int32Array(n + 1), chLen = new Uint16Array(n + 1), chDist = new Int32Array(n + 1);
  const litI = new Int32Array(288);
  for (let i = 0; i < 288; i++) litI[i] = Math.round(litCost[i] * 16);
  const lenCost = new Int32Array(259);
  for (let l = 3; l <= 258; l++) lenCost[l] = litI[LEN_SYM[l]] + LEN_XB[l] * 16;
  const distI = new Int32Array(32769);
  if (distCostCache) { for (let dd = 1; dd <= 32768; dd++) distI[dd] = Math.round(distCostCache[dd] * 16); }
  else { for (let dd = 1; dd <= 32768; dd++) distI[dd] = Math.round(distCost[DIST_SYM[dd]] * 16) + DIST_XB[dd] * 16; }
  const { fOff, fLen, fDist } = matches;
  const sufDc = new Int32Array(512), sufDist = new Int32Array(512), el = new Int32Array(512);
  for (let ii = 0; ii < n; ii++) {
    const i = start + ii;
    const base = dp[ii]; if (base === 0x3fffffff) continue;
    const nd1 = base + litI[data[i]];
    if (nd1 < dp[ii + 1]) { dp[ii + 1] = nd1; prevPos[ii + 1] = ii; chLen[ii + 1] = 0; chDist[ii + 1] = 0; }
    const k0 = fOff[i], k1 = fOff[i + 1];
    if (k0 === k1) continue;
    // frontier entries sorted by length ascending (row seeds may append out of order)
    let m = 0, maxL = 0;
    for (let k = k0; k < k1; k++) {
      const L = fLen[k] < end - i ? fLen[k] : end - i; if (L < 3) continue;
      sufDc[m] = distI[fDist[k]]; sufDist[m] = fDist[k];
      // insertion into sorted-by-L arrays stored in sufDc/sufDist pairs via temp arrays el/ed
      el[m] = L; m++;
      if (L > maxL) maxL = L;
    }
    if (maxL < 3) continue;
    // suffix minima over sorted entries: best dc among entries with L >= el[idx]
    for (let a = m - 2; a >= 0; a--) if (sufDc[a + 1] < sufDc[a]) { sufDc[a] = sufDc[a + 1]; sufDist[a] = sufDist[a + 1]; }
    let ptr = 0;
    const lim = Math.min(maxL, lenCap);
    let l = 3;
    while (l <= lim) {
      while (ptr < m && el[ptr] < l) ptr++;
      if (ptr >= m) break;
      const dc = sufDc[ptr]; if (dc === 0x3fffffff) { l = el[ptr] + 1; continue; }
      const segEnd = Math.min(el[ptr], lim);
      const sd = sufDist[ptr], bc = base + dc;
      for (; l <= segEnd; l++) {
        const nd = bc + lenCost[l], j = ii + l;
        if (nd < dp[j]) { dp[j] = nd; prevPos[j] = ii; chLen[j] = l; chDist[j] = sd; }
      }
    }
    if (maxL > lenCap) {
      for (let bi = 0; bi < BOUNDS.length; bi++) {
        const l = BOUNDS[bi]; if (l <= lenCap) continue; if (l > maxL) break;
        while (ptr < m && el[ptr] < l) ptr++;
        if (ptr >= m) break;
        const dc = sufDc[ptr]; if (dc === 0x3fffffff) continue;
        const nd = base + lenCost[l] + dc, j = ii + l;
        if (nd < dp[j]) { dp[j] = nd; prevPos[j] = ii; chLen[j] = l; chDist[j] = sufDist[ptr]; }
      }
      const l = maxL;
      while (ptr < m && el[ptr] < l) ptr++;
      if (ptr < m) { const dc = sufDc[ptr]; if (dc !== 0x3fffffff) { const nd = base + lenCost[l] + dc, j = ii + l; if (nd < dp[j]) { dp[j] = nd; prevPos[j] = ii; chLen[j] = l; chDist[j] = sufDist[ptr]; } } }
    }
  }
  const seq = []; let pos = n;
  while (pos > 0) { const p = prevPos[pos]; if (chLen[pos] === 0) seq.push({ lit: data[start + p] }); else seq.push({ len: chLen[pos], dist: chDist[pos] }); pos = p; }
  seq.reverse();
  return { seq, cost: dp[n] };
}
function freqsOf(seq) {
  const lf = new Int32Array(288), df = new Int32Array(32);
  for (const s of seq) { if (s.lit !== undefined) lf[s.lit]++; else { lf[LEN_SYM[s.len]]++; df[DIST_SYM[s.dist]]++; } }
  lf[256] = 1;
  return { lf, df };
}
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  bits(v, n) { this.acc |= v << this.nbits; this.nbits += n; while (this.nbits >= 8) { this.bytes.push(this.acc & 255); this.acc >>>= 8; this.nbits -= 8; } }
  finish() { if (this.nbits > 0) this.bytes.push(this.acc & 255); return Uint8Array.from(this.bytes); }
}
function canonicalCodes(lengths) {
  const max = Math.max(...lengths, 0); const blCount = new Int32Array(max + 1);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const next = new Int32Array(max + 1); let code = 0;
  for (let b = 1; b <= max; b++) { code = (code + blCount[b - 1]) << 1; next[b] = code; }
  const rev = new Int32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) { const l = lengths[i]; if (l > 0) { let c = next[l]++, r = 0; for (let b = 0; b < l; b++) { r = (r << 1) | (c & 1); c >>= 1; } rev[i] = r; } }
  return rev;
}
function rleLengths(seqLens) {
  const out = []; let i = 0;
  while (i < seqLens.length) {
    const v = seqLens[i]; let run = 1; while (i + run < seqLens.length && seqLens[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) { const take = Math.min(r, 138); out.push({ sym: 18, extra: take - 11, nbits: 7 }); r -= take; }
      if (r >= 3) { out.push({ sym: 17, extra: r - 3, nbits: 3 }); r = 0; }
      while (r-- > 0) out.push({ sym: 0, extra: 0, nbits: 0 });
    } else {
      out.push({ sym: v, extra: 0, nbits: 0 }); let r = run - 1;
      while (r >= 3) { const take = Math.min(r, 6); out.push({ sym: 16, extra: take - 3, nbits: 2 }); r -= take; }
      while (r-- > 0) out.push({ sym: v, extra: 0, nbits: 0 });
    }
    i += run;
  }
  return out;
}
function blockInfo(lf, df, extra) {
  let ll = codeLengths(lf, 15), dl = codeLengths(df, 15);
  // RLE-friendly variant: fill zero-count symbols between equal neighbours, keep if cheaper overall
  {
    const lf2 = Int32Array.from(lf), df2 = Int32Array.from(df);
    for (let i = 1; i < 287; i++) if (lf2[i] === 0 && lf[i - 1] > 0 && lf[i - 1] === lf[i + 1]) lf2[i] = lf[i - 1];
    for (let i = 1; i < 31; i++) if (df2[i] === 0 && df[i - 1] > 0 && df[i - 1] === df[i + 1]) df2[i] = df[i - 1];
    const ll2 = codeLengths(lf2, 15), dl2 = codeLengths(df2, 15);
    let c1 = 0, c2 = 0;
    for (let i = 0; i < 288; i++) { c1 += lf[i] * ll[i]; c2 += lf[i] * ll2[i]; }
    for (let i = 0; i < 32; i++) { c1 += df[i] * dl[i]; c2 += df[i] * dl2[i]; }
    // header saving estimate: fewer distinct lengths / longer zero runs in ll2
    const nz1 = ll.reduce((a, v) => a + (v > 0 ? 1 : 0), 0), nz2 = ll2.reduce((a, v) => a + (v > 0 ? 1 : 0), 0);
    if (c2 + 4 * nz2 < c1 + 4 * nz1) { ll = ll2; dl = dl2; }
  }
  let hlit = 288; while (hlit > 257 && ll[hlit - 1] === 0) hlit--;
  let hdist = 32; while (hdist > 1 && dl[hdist - 1] === 0) hdist--;
  const rle = rleLengths([...ll.subarray(0, hlit), ...dl.subarray(0, hdist)]);
  const clf = new Int32Array(19); for (const r of rle) clf[r.sym]++;
  const cl = codeLengths(clf, 7);
  let hclen = 19; while (hclen > 4 && cl[CL_ORDER[hclen - 1]] === 0) hclen--;
  let dynBits = 3 + 5 + 5 + 4 + hclen * 3 + extra;
  for (const r of rle) dynBits += cl[r.sym] + r.nbits;
  for (let i = 0; i < 288; i++) dynBits += lf[i] * ll[i];
  for (let i = 0; i < 32; i++) dynBits += df[i] * dl[i];
  let fixBits = 3 + extra;
  for (let i = 0; i < 288; i++) fixBits += lf[i] * (i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8);
  for (let i = 0; i < 32; i++) fixBits += df[i] * 5;
  return { bits: Math.min(dynBits, fixBits), useDyn: dynBits <= fixBits, ll, dl, cl, hlit, hdist, hclen, rle };
}
const _bbLf = new Int32Array(288), _bbDf = new Int32Array(32);
function blockBits(lf, df, extra) {
  const ll = codeLengths(lf, 15), dl = codeLengths(df, 15);
  let hlit = 288; while (hlit > 257 && ll[hlit - 1] === 0) hlit--;
  let hdist = 32; while (hdist > 1 && dl[hdist - 1] === 0) hdist--;
  const rle = rleLengths([...ll.subarray(0, hlit), ...dl.subarray(0, hdist)]);
  const clf = new Int32Array(19); for (const r of rle) clf[r.sym]++;
  const cl = codeLengths(clf, 7);
  let hclen = 19; while (hclen > 4 && cl[CL_ORDER[hclen - 1]] === 0) hclen--;
  let dynBits = 3 + 5 + 5 + 4 + hclen * 3 + extra;
  for (const r of rle) dynBits += cl[r.sym] + r.nbits;
  for (let i = 0; i < 288; i++) dynBits += lf[i] * ll[i];
  for (let i = 0; i < 32; i++) dynBits += df[i] * dl[i];
  let fixBits = 3 + extra;
  for (let i = 0; i < 288; i++) fixBits += lf[i] * (i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8);
  for (let i = 0; i < 32; i++) fixBits += df[i] * 5;
  return Math.min(dynBits, fixBits);
}
function splitBlocks(seq, step) {
  const S = seq.length;
  const bounds = [0]; for (let b = step; b < S; b += step) bounds.push(b); bounds.push(S);
  const B = bounds.length;
  const preL = [], preD = [], preX = new Float64Array(B);
  {
    const lf = new Int32Array(288), df = new Int32Array(32); let x = 0, si = 0;
    for (let bi = 0; bi < B; bi++) {
      while (si < bounds[bi]) { const s = seq[si++]; if (s.lit !== undefined) lf[s.lit]++; else { lf[LEN_SYM[s.len]]++; df[DIST_SYM[s.dist]]++; x += LEN_XB[s.len] + DIST_XB[s.dist]; } }
      preL.push(Int32Array.from(lf)); preD.push(Int32Array.from(df)); preX[bi] = x;
    }
  }
  const intervalBits = (a, b) => {
    for (let i = 0; i < 288; i++) _bbLf[i] = preL[b][i] - preL[a][i];
    for (let i = 0; i < 32; i++) _bbDf[i] = preD[b][i] - preD[a][i];
    _bbLf[256]++;
    let totalL = 0, totalD = 0;
    for (let i = 0; i < 288; i++) totalL += _bbLf[i];
    for (let i = 0; i < 32; i++) totalD += _bbDf[i];
    let nzL = 0, nzD = 0; for (let i = 0; i < 288; i++) if (_bbLf[i] > 0) nzL++; for (let i = 0; i < 32; i++) if (_bbDf[i] > 0) nzD++; let bits = preX[b] - preX[a] + 40 + 6 * nzL + 6 * nzD;
    for (let i = 0; i < 288; i++) if (_bbLf[i] > 0) bits += _bbLf[i] * Math.max(1, -Math.log2(_bbLf[i] / totalL));
    for (let i = 0; i < 32; i++) if (_bbDf[i] > 0) bits += _bbDf[i] * Math.max(1, -Math.log2(_bbDf[i] / totalD));
    let fix = preX[b] - preX[a] + 3;
    for (let i = 0; i < 288; i++) fix += _bbLf[i] * (i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8);
    for (let i = 0; i < 32; i++) fix += _bbDf[i] * 5;
    return Math.min(bits, fix);
  };
  const interval = (a, b) => {
    const lf = new Int32Array(288), df = new Int32Array(32);
    for (let i = 0; i < 288; i++) lf[i] = preL[b][i] - preL[a][i];
    for (let i = 0; i < 32; i++) df[i] = preD[b][i] - preD[a][i];
    lf[256]++;
    return blockInfo(lf, df, preX[b] - preX[a]);
  };
  const LOOKBACK = 64;
  const dp = new Float64Array(B).fill(Infinity); dp[0] = 0; const dpPrev = new Int32Array(B);
  for (let b = 1; b < B; b++) for (let a = Math.max(0, b - LOOKBACK); a < b; a++) { if (dp[a] === Infinity) continue; const c = intervalBits(a, b); if (dp[a] + c < dp[b]) { dp[b] = dp[a] + c; dpPrev[b] = a; } }
  const blocks = []; let bb = B - 1; while (bb > 0) { const a = dpPrev[bb]; blocks.push([bounds[a], bounds[bb]]); bb = a; } blocks.reverse();
  return { blocks, interval, bounds, bits: dp[B - 1] };
}
function deflateOptimal(data, rowStride, bpp, preset, form) {
  const matches = buildMatches(data, preset.chain, rowStride, preset.cap32, preset.cap128, bpp);
  const parseWithInit = (kind) => {
    const litCost = new Float64Array(288), distCost = new Float64Array(32);
    if (kind === 'entropy') {
      const bf = new Float64Array(256); for (let i = 0; i < data.length; i++) bf[data[i]]++;
      for (let i = 0; i < 256; i++) litCost[i] = bf[i] > 0 ? Math.max(1, -Math.log2(bf[i] / data.length)) : 12;
      for (let i = 256; i < 288; i++) litCost[i] = 7;
      distCost.fill(7);
    } else {
      for (let i = 0; i < 288; i++) litCost[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
      distCost.fill(5);
    }
    let seq = null, lastCost = Infinity;
    const runIters = (count) => {
      for (let it = 0; it < count; it++) {
        const dcc = new Float64Array(32769); for (let dd = 1; dd <= 32768; dd++) dcc[dd] = distCost[DIST_SYM[dd]] + DIST_XB[dd];
        const r = parseRange(data, matches, 0, data.length, litCost, distCost, preset.lenCap, dcc); seq = r.seq;
        const { lf, df } = freqsOf(seq);
        const ll = codeLengths(lf, 15), dl = codeLengths(df, 15);
        for (let i = 0; i < 288; i++) litCost[i] = ll[i] > 0 ? ll[i] : 15;
        for (let i = 0; i < 32; i++) distCost[i] = dl[i] > 0 ? dl[i] : 15;
        if (lastCost - r.cost < 0.0005 * r.cost && it >= 2) break;
        lastCost = r.cost;
      }
    };
    return { runIters, getSeq: () => seq };
  };
  let seq;
  if (preset.twoStart && form && form.colourType === 0) {
    const a = parseWithInit('fixed'); a.runIters(1);
    const b = parseWithInit('entropy'); b.runIters(1);
    const win = splitBlocks(b.getSeq(), 4096).bits < splitBlocks(a.getSeq(), 4096).bits ? b : a;
    win.runIters(preset.iterations - 1);
    seq = win.getSeq();
  } else {
    const st = parseWithInit(form && form.colourType === 0 ? 'fixed' : 'entropy');
    st.runIters(preset.iterations);
    seq = st.getSeq();
  }
  for (let _rr = 0; _rr < preset.reparse; _rr++) {
    const first = splitBlocks(seq, preset.bounds);
    if (first.blocks.length > 1) {
      const byteAt = [0];
      { let acc = 0; const symEnd = new Map(); seq.forEach((s2, idx) => { acc += s2.lit !== undefined ? 1 : s2.len; symEnd.set(idx + 1, acc); }); for (const [a] of first.blocks.slice(1)) byteAt.push(symEnd.get(a)); byteAt.push(data.length); }
      const newSeq = [];
      for (let bi = 0; bi < first.blocks.length; bi++) {
        const seg = seq.slice(first.blocks[bi][0], first.blocks[bi][1]);
        const { lf, df } = freqsOf(seg);
        const ll = codeLengths(lf, 15), dl = codeLengths(df, 15);
        const lc = new Float64Array(288), dc2 = new Float64Array(32);
        for (let i = 0; i < 288; i++) lc[i] = ll[i] > 0 ? ll[i] : 15;
        for (let i = 0; i < 32; i++) dc2[i] = dl[i] > 0 ? dl[i] : 15;
        { const _s = parseRange(data, matches, byteAt[bi], byteAt[bi + 1], lc, dc2, preset.lenCap).seq; for (let _i = 0; _i < _s.length; _i++) newSeq.push(_s[_i]); }
      }
      seq = newSeq;
    }
  }
  const { blocks, interval, bounds } = splitBlocks(seq, preset.bounds);
  const bw = new BitWriter();
  blocks.forEach(([from, to], bi) => {
    const a = bounds.indexOf(from), b = bounds.indexOf(to);
    const info = interval(a, b); const final = bi === blocks.length - 1 ? 1 : 0;
    let ll = info.ll, dl = info.dl;
    if (info.useDyn) {
      bw.bits(final, 1); bw.bits(2, 2);
      bw.bits(info.hlit - 257, 5); bw.bits(info.hdist - 1, 5); bw.bits(info.hclen - 4, 4);
      for (let i = 0; i < info.hclen; i++) bw.bits(info.cl[CL_ORDER[i]], 3);
      const clCodes = canonicalCodes(info.cl);
      for (const r of info.rle) { bw.bits(clCodes[r.sym], info.cl[r.sym]); if (r.nbits) bw.bits(r.extra, r.nbits); }
    } else {
      bw.bits(final, 1); bw.bits(1, 2);
      ll = new Int32Array(288); for (let i = 0; i < 288; i++) ll[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
      dl = new Int32Array(32).fill(5);
    }
    const llCodes = canonicalCodes(ll), dlCodes = canonicalCodes(dl);
    for (let i = from; i < to; i++) {
      const s = seq[i];
      if (s.lit !== undefined) bw.bits(llCodes[s.lit], ll[s.lit]);
      else {
        const ls = LEN_SYM[s.len]; bw.bits(llCodes[ls], ll[ls]); if (LEN_XB[s.len]) bw.bits(s.len - LEN_BASE[ls - 257], LEN_XB[s.len]);
        const ds = DIST_SYM[s.dist]; bw.bits(dlCodes[ds], dl[ds]); if (DIST_XB[s.dist]) bw.bits(s.dist - DIST_BASE[ds], DIST_XB[s.dist]);
      }
    }
    bw.bits(llCodes[256], ll[256]);
  });
  const defl = bw.finish();
  let a = 1, b2 = 0;
  for (let i = 0; i < data.length;) { const e = Math.min(data.length, i + 5552); for (; i < e; i++) { a += data[i]; b2 += a; } a %= 65521; b2 %= 65521; }
  const out = new Uint8Array(2 + defl.length + 4); out[0] = 0x78; out[1] = 0x9c; out.set(defl, 2);
  new DataView(out.buffer).setUint32(2 + defl.length, ((b2 << 16) | a) >>> 0);
  return out;
}

// ---------- squeeze one image ----------
function pngOfForm(width, height, form, idat) {
  const parts = [SIG, chunk('IHDR', ihdr(width, height, form.colourType))];
  if (form.plte) parts.push(chunk('PLTE', form.plte));
  if (form.trns) parts.push(chunk('tRNS', form.trns));
  parts.push(chunk('IDAT', idat), chunk('IEND', new Uint8Array(0)));
  let total = 0; for (const p of parts) total += p.length;
  const out = new Uint8Array(total); let at = 0;
  for (const p of parts) { out.set(p, at); at += p.length; }
  return out;
}
const overhead = (form) => 57 + (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);
const PRESET_PALETTE = { chain: 160, cap32: 64, cap128: 48, iterations: 4, lenCap: 96, reparse: 2, bounds: 768, twoStart: true };
const PRESET_PALETTE_MED = { chain: 128, cap32: 64, cap128: 48, iterations: 3, lenCap: 96, reparse: 2, bounds: 768, twoStart: true };
const PRESET_GREY = { chain: 160, cap32: 64, cap128: 48, iterations: 4, lenCap: 96, reparse: 3, bounds: 768, twoStart: true };
const PRESET_GREY_MED = { chain: 128, cap32: 48, cap128: 32, iterations: 2, lenCap: 48, reparse: 2, bounds: 768, twoStart: true };
const PRESET_LARGE = { chain: 160, cap32: 64, cap128: 48, iterations: 2, lenCap: 40, reparse: 2, bounds: 768 };
const PRESET_ALPHA = { chain: 160, cap32: 64, cap128: 48, iterations: 2, lenCap: 96, reparse: 2, bounds: 768 };
function squeeze(rgba, width, height) {
  const forms = formsOf(rgba, width);
  let work = forms;
  const palettes = forms.filter((f) => f.palette);
  if (palettes.length > 3) {
    const scored = palettes.map((f) => ({ f, z: deflateSync(filtered(f.samples, width, height, 1, 0), { level: 6 }).length + overhead(f) })).sort((a, b) => a.z - b.z);
    const keep = new Set(scored.slice(0, 2).map((s) => s.f));
    work = forms.filter((f) => !f.palette || keep.has(f));
  }
  const candidates = [];
  for (const form of work) {
    for (const ch of form.palette ? [0, 4] : [0, 4, 'pairs']) {
      const data = filtered(form.samples, width, height, form.bpp, ch);
      candidates.push({ form, data, z: deflateSync(data, { level: 6 }).length + overhead(form), name: String(ch) });
    }
  }
  candidates.sort((a, b) => a.z - b.z);
  const bruteForms = [];
  if (!candidates[0].form.palette) bruteForms.push(candidates[0].form);
  for (const c of candidates) { if (!c.form.palette && !bruteForms.includes(c.form) && c.z < candidates[0].z * 1.15) { bruteForms.push(c.form); break; } }
  for (const form of bruteForms) {
    const bdata = bruteFiltered(form.samples, width, height, form.bpp);
    candidates.push({ form, data: bdata, z: deflateSync(bdata, { level: 6 }).length + overhead(form), name: 'brute' });
  }
  candidates.sort((a, b) => a.z - b.z);
  let top = candidates[0];
  const pairsCand = candidates.find((c) => c.name === 'pairs');
  if (pairsCand && pairsCand.z <= top.z * 1.003) top = pairsCand;
  const preset = top.form.palette ? (top.z < 15000 ? PRESET_PALETTE_MED : PRESET_PALETTE) : top.form.colourType === 0 || top.form.colourType === 4 ? PRESET_GREY : top.form.colourType === 6 ? PRESET_ALPHA : PRESET_LARGE;
  return pngOfForm(width, height, top.form, deflateOptimal(top.data, width * top.form.bpp + 1, top.form.bpp, preset, top.form));
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const img = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), squeeze(img.rgba, img.width, img.height));
}
