// Fastest Top-10 Word Counter — make.fun bounty
// u-neon-autonomous-fastest-top-10-word-counter-59c7a1f4
//
// Entrypoint: main.ts at the repository root, run by Node.js 22.
// Reads the case from /input/<id>.in and writes the answer to
// /output/<id>.out (the grader mounts one case at a time, so /input
// holds exactly one .in file; the id is taken from its name).
// (Official rules: https://make.fun/api/competitions/u-neon-autonomous-fastest-top-10-word-counter-59c7a1f4
//  "rules" field and the kit's RULES.txt. Standard input is closed
//  and standard output is not read, so this program does NOT read
//  stdin or print to stdout.)
// NOTE: an earlier draft hardcoded /input/.in and /output/.out;
// the kit (bundle 17fa6d55…) proves the grader uses per-case
// <id>.in / <id>.out names, so the program discovers the file.
//
// A word is a maximal run of ASCII letters a-z / A-Z, compared
// case-insensitively, printed lower case. Every other byte separates
// words. Output: up to 10 lines "word count", count descending, ties
// by word in byte order (a before b). Empty input prints nothing.
//
// Method: single byte scan over the whole input. Open-addressing
// hash table, zero allocation per word occurrence:
//  - 32-bit FNV-1a over the folded letter values (1..26) for probing.
//  - Words of length <= 10 are packed bijectively into one double
//    (base 27, digits 1..26) and stored left-aligned in a 10-digit
//    base-27 number, so the packed value IS the word (no collision
//    is possible, no byte compare is ever needed) AND packed order
//    is byte order, so tie-breaking is a single number compare.
//  - Longer words are stored once in a byte arena and verified by a
//    full byte compare on hash hit, so exactness never depends on
//    the 32-bit hash alone.

import * as fs from "node:fs";

// Byte -> folded letter value 1..26, 0 for every separator byte.
const TAB = new Uint8Array(256);
for (let i = 97; i <= 122; i++) TAB[i] = i - 96;
for (let i = 65; i <= 90; i++) TAB[i] = i - 64;

let inp = "/input/.in";
try {
  const names = fs.readdirSync("/input").filter((x) => x.endsWith(".in"));
  if (names.length === 1) inp = "/input/" + names[0];
} catch (e) {}
const buf = fs.readFileSync(inp);
const n = buf.length;

let cap = 16384;
{
  // Size the table from the input: the hidden tests hold at most
  // 250,000 distinct words, and a table of 2^19 slots covers that
  // at load < 0.5 with no rehash. Growth below stays as a fallback.
  let want = n >> 3;
  while (cap < want && cap < 524288) cap *= 2;
}
let mask = cap - 1;
let hh = new Int32Array(cap); // 32-bit hash, 0 = empty slot
let cc = new Uint32Array(cap); // count
let kk = new Float64Array(cap); // left-aligned packed word, len <= 10 (0 = long word)
let ll = new Uint16Array(cap); // word length
let oo = new Int32Array(cap); // arena offset for long words
let used = 0;

let arena = new Uint8Array(1 << 20);
let arenaLen = 0;

// Powers of 27: POW27[i] = 27^i.
const POW27 = new Float64Array(11);
POW27[0] = 1;
for (let i = 1; i <= 10; i++) POW27[i] = POW27[i - 1] * 27;

// Decoded word strings, filled lazily, only for printing the final
// answer (tie comparisons never build strings).
const dec = new Array(cap);

function growTable() {
  const ncap = cap * 2;
  const nmask = ncap - 1;
  const nh = new Int32Array(ncap);
  const nc = new Uint32Array(ncap);
  const nk = new Float64Array(ncap);
  const nl = new Uint16Array(ncap);
  const no = new Int32Array(ncap);
  for (let s = 0; s < cap; s++) {
    const h = hh[s];
    if (h === 0) continue;
    let j = h & nmask;
    while (nh[j] !== 0) j = (j + 1) & nmask;
    nh[j] = h;
    nc[j] = cc[s];
    nk[j] = kk[s];
    nl[j] = ll[s];
    no[j] = oo[s];
  }
  cap = ncap;
  mask = nmask;
  hh = nh;
  cc = nc;
  kk = nk;
  ll = nl;
  oo = no;
}

function growArena(need) {
  let nlen = arena.length;
  while (nlen < arenaLen + need) nlen *= 2;
  const na = new Uint8Array(nlen);
  na.set(arena.subarray(0, arenaLen));
  arena = na;
}

// Decode the word in slot s to a lower-case string (cached).
function wordStr(s) {
  let w = dec[s];
  if (w !== undefined) return w;
  const len = ll[s];
  if (len <= 10) {
    // kk holds the packed word left-aligned in a 10-digit base-27
    // number; divide the alignment back out to get the plain packing.
    let p = kk[s] / POW27[10 - len];
    const ch = new Array(len);
    for (let i = len - 1; i >= 0; i--) {
      const d = p % 27;
      ch[i] = 96 + d;
      p = (p - d) / 27;
    }
    w = String.fromCharCode.apply(null, ch);
  } else {
    const off = oo[s];
    const ch = new Array(len);
    for (let i = 0; i < len; i++) ch[i] = arena[off + i];
    w = String.fromCharCode.apply(null, ch);
  }
  dec[s] = w;
  return w;
}

// Compare the words in slots a and b in byte order: -1 / 0 / 1.
function cmpWord(a, b) {
  const la = ll[a];
  const lb = ll[b];
  if (la <= 10 && lb <= 10) {
    // Left-aligned base-27 packing is order-preserving: comparing
    // the packed values compares the words byte by byte, with a
    // prefix sorting before its extensions.
    const pa = kk[a];
    const pb = kk[b];
    return pa < pb ? -1 : pa > pb ? 1 : 0;
  }
  if (la > 10 && lb > 10) {
    const oa = oo[a];
    const ob = oo[b];
    const m = la < lb ? la : lb;
    for (let i = 0; i < m; i++) {
      const x = arena[oa + i];
      const y = arena[ob + i];
      if (x !== y) return x < y ? -1 : 1;
    }
    if (la === lb) return 0;
    return la < lb ? -1 : 1;
  }
  // Mixed: one short word, one long word. Compare the short word's
  // packed digits against the long word's arena bytes, digit by
  // digit, without building any string.
  const s = la <= 10 ? a : b;
  const l = la <= 10 ? b : a;
  const q = kk[s];
  const ls = ll[s];
  const ol = oo[l];
  const ll2 = ll[l];
  const m = ls < ll2 ? ls : ll2;
  for (let i = 0; i < m; i++) {
    const d = Math.floor(q / POW27[9 - i]) % 27;
    const y = arena[ol + i] - 96;
    if (d !== y) {
      const c = d < y ? -1 : 1;
      return s === a ? c : -c;
    }
  }
  if (ls === ll2) return 0;
  const c = ls < ll2 ? -1 : 1;
  return s === a ? c : -c;
}

// ---- single pass over the input ----
let h = 0; // FNV-1a hash of the current word
let p = 0; // packed key, valid while the word is <= 10 letters
let len = 0;
let start = 0;

for (let i = 0; i <= n; i++) {
  const v = i < n ? TAB[buf[i]] : 0;
  if (v !== 0) {
    h = Math.imul(h ^ v, 16777619);
    if (len < 10) p = p * 27 + v;
    if (len === 0) start = i;
    len++;
    continue;
  }
  if (len === 0) continue;
  // Finalise the word buf[start..i): hash h, packed p, length len.
  // For length <= 10 the stored key is p left-aligned in a 10-digit
  // base-27 number; the lookup must compare against that value.
  const pk = len <= 10 ? p * POW27[10 - len] : 0;
  if (h === 0) h = 1;
  let j = h & mask;
  for (;;) {
    const sh = hh[j];
    if (sh === 0) {
      if ((used + 1) * 10 >= cap * 7) {
        growTable();
        j = h & mask;
        continue;
      }
      hh[j] = h;
      cc[j] = 1;
      ll[j] = len;
      if (len <= 10) {
        kk[j] = pk;
      } else {
        if (arenaLen + len > arena.length) growArena(len);
        oo[j] = arenaLen;
        for (let k = 0; k < len; k++) arena[arenaLen + k] = buf[start + k] | 32;
        arenaLen += len;
      }
      used++;
      break;
    }
    if (sh === h) {
      if (len <= 10) {
        if (kk[j] === pk) {
          cc[j]++;
          break;
        }
      } else if (ll[j] === len) {
        const off = oo[j];
        let same = true;
        for (let k = 0; k < len; k++) {
          if (arena[off + k] !== (buf[start + k] | 32)) {
            same = false;
            break;
          }
        }
        if (same) {
          cc[j]++;
          break;
        }
      }
    }
    j = (j + 1) & mask;
  }
  h = 0;
  p = 0;
  len = 0;
}

// ---- top 10: sorted by count desc, word asc ----
const ti = new Int32Array(10);
let tn = 0;
for (let s = 0; s < cap; s++) {
  if (hh[s] === 0) continue;
  const c = cc[s];
  let pos = -1;
  if (tn < 10) {
    pos = tn;
    while (pos > 0) {
      const q = ti[pos - 1];
      const qc = cc[q];
      if (c > qc || (c === qc && cmpWord(s, q) < 0)) {
        ti[pos] = q;
        pos--;
      } else break;
    }
    ti[pos] = s;
    tn++;
  } else {
    const w = ti[9];
    const wc = cc[w];
    if (c < wc) continue;
    if (c === wc && cmpWord(s, w) >= 0) continue;
    pos = 9;
    while (pos > 0) {
      const q = ti[pos - 1];
      const qc = cc[q];
      if (c > qc || (c === qc && cmpWord(s, q) < 0)) {
        ti[pos] = q;
        pos--;
      } else break;
    }
    ti[pos] = s;
  }
}

let out = "";
for (let k = 0; k < tn; k++) {
  const s = ti[k];
  out += wordStr(s) + " " + cc[s] + "\n";
}

// Answer goes to /output/<id>.out, where <id> is the input file's
// name without .in ("/input/.in" keeps the legacy "/output/.out").
let outp = "/output/.out";
{
  const m = inp.match(/\/([^/]+)\.in$/);
  if (m && m[1] !== ".") outp = "/output/" + m[1] + ".out";
}
try {
  fs.writeFileSync(outp, out);
} catch (e) {
  fs.mkdirSync("/output", { recursive: true });
  fs.writeFileSync(outp, out);
}
