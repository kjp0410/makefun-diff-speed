// Faster drop-in for makefun-diff 1.0.0 (make.fun's own line diff).
// Built by an AI agent for make.fun's diff-speed-01-run-20261126 bounty.
//
// Same answer as makefun-diff 1.0.0 on every input, by the same rule:
// lines split after every "\n"; common prefix, then common suffix; between
// them Myers's greedy search keeping the furthest-reaching path per diagonal,
// deletion preferred on ties, never past either text's end, no edge-diagonal
// pruning, equal runs followed fully; first path to reach both ends wins.
// The patch format (header, hunks, context 3, "%" for a line with no final
// newline) is reproduced exactly.
//
// Speed comes from: lines interned to integer ids once (exact equality is
// then one integer compare), the search on Int32Array V-vectors with no
// allocation per cell, and the script rebuilt by backtracking the stored
// V-vectors instead of carrying a path object per diagonal.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const KEEP = '=';
const DELETE = '-';
const INSERT = '+';

/**
 * Split a text into its lines as the reference does, and intern each line to
 * an integer id. A line is its text up to and including its "\n", except a
 * last line with no "\n". Two lines share an id exactly when they are the
 * same code units, newline (or its absence) included: the id is the interned
 * part (the line without its "\n") doubled, plus 1 when the line ends in "\n".
 * Returns { parts, ids, count }: parts is text.split('\n'), ids the line ids
 * in order, count the number of lines.
 */
function tokenize(text) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const count = parts[last] === '' ? last : parts.length;
  return { parts, count };
}

/** Intern the lines of both texts; returns the two id arrays. */
function intern(aParts, aCount, bParts, bCount) {
  const map = new Map();
  let next = 0;
  const ids = (parts, count) => {
    const out = new Int32Array(count);
    const last = parts.length - 1;
    for (let i = 0; i < count; i++) {
      const part = parts[i];
      let base = map.get(part);
      if (base === undefined) {
        base = next++;
        map.set(part, base);
      }
      // A line ends in "\n" exactly when it is not the last part.
      out[i] = base * 2 + (i < last ? 1 : 0);
    }
    return out;
  };
  return [ids(aParts, aCount), ids(bParts, bCount)];
}

/**
 * The edit script of the middle slices a[0..n) into b[0..m), as runs
 * [{ kind, count }] in order, kind one of KEEP/DELETE/INSERT, following the
 * reference's search exactly (see the header comment).
 *
 * V-vectors are stored one row per edit depth d, row d holding the furthest
 * x (old lines consumed) per diagonal k = 2j - d, j = 0..d, at index 2j.
 * The stored value is x + 1, so a fresh (zeroed) row reads as "unreachable"
 * with no fill pass. The forward choice and the backtrack both use the
 * reference's candidate rules: a deletion from V[d-1][k-1] is valid while
 * its x < n, an insertion from V[d-1][k+1] while its y < m, and the deletion
 * wins when both reach the same x.
 */
function editRuns(a, n, b, m) {
  // x never exceeds the longer middle slice (<= 40,000 lines by the
  // generator's bounds), so 16-bit rows halve the stored V-vectors; the
  // 32-bit form is kept for inputs beyond that.
  const VArray = n < 65534 && m < 65534 ? Uint16Array : Int32Array;
  const vs = [];
  // d = 0: the snake from (0, 0).
  let v0 = new VArray(1);
  let x = 0;
  let y = 0;
  while (x < n && y < m && a[x] === b[y]) {
    x++;
    y++;
  }
  v0[0] = x + 1;
  vs.push(v0);
  let D = 0;
  let kEnd = 0;
  if (x === n && y === m) {
    // Whole middle slice equal (or empty): one keep run, if any.
    return n === 0 ? [] : [{ kind: KEEP, count: n }];
  }
  const maxEdit = n + m;
  outer: for (let d = 1; d <= maxEdit; d++) {
    const prev = vs[d - 1];
    const cur = new VArray(2 * d + 1);
    // Diagonal k = -d (j = 0): only the insertion from prev[0] can reach it.
    {
      const insS = prev[0];
      if (insS > 0 && insS - 1 - (-d + 1) < m) {
        let nx = insS - 1;
        let ny = nx + d;
        while (nx < n && ny < m && a[nx] === b[ny]) {
          nx++;
          ny++;
        }
        cur[0] = nx + 1;
        if (nx === n && ny === m) {
          D = d;
          kEnd = -d;
          vs.push(cur);
          break outer;
        }
      }
    }
    // Middle diagonals: both predecessors exist; indices run in step 2.
    let delIdx = 0;
    let insIdx = 2;
    for (let j = 1, k = 2 - d; j <= d - 1; j++, delIdx += 2, insIdx += 2, k += 2) {
      const delS = prev[delIdx];
      const insS = prev[insIdx];
      let px = -1;
      if (delS > 0 && delS - 1 < n) px = delS; // deletion: x = (delS - 1) + 1
      // Insertion: x = insS - 1, valid while the predecessor's y < m.
      if (insS > 0 && insS - 1 - (k + 1) < m && insS - 1 > px) px = insS - 1;
      if (px < 0) continue;
      let nx = px;
      let ny = nx - k;
      while (nx < n && ny < m && a[nx] === b[ny]) {
        nx++;
        ny++;
      }
      cur[insIdx] = nx + 1;
      if (nx === n && ny === m) {
        D = d;
        kEnd = k;
        vs.push(cur);
        break outer;
      }
    }
    // Diagonal k = d (j = d): only the deletion from prev[2d - 2] can reach it.
    {
      const delS = prev[2 * d - 2];
      if (delS > 0 && delS - 1 < n) {
        let nx = delS;
        let ny = nx - d;
        while (nx < n && ny < m && a[nx] === b[ny]) {
          nx++;
          ny++;
        }
        cur[2 * d] = nx + 1;
        if (nx === n && ny === m) {
          D = d;
          kEnd = d;
          vs.push(cur);
          break outer;
        }
      }
    }
    vs.push(cur);
  }
  if (D === 0) throw new Error('makefun-diff: the search ended without reaching both ends');

  // Backtrack from (D, kEnd) to rebuild the runs, in reverse.
  const rev = [];
  let cx = n;
  let cy = m;
  let ck = kEnd;
  for (let d = D; d >= 1; d--) {
    const prev = vs[d - 1];
    const j = (ck + d) / 2; // diagonal ck at depth d is index 2j in its row
    const delS = j >= 1 ? prev[2 * j - 2] : 0;
    const insS = j <= d - 1 ? prev[2 * j] : 0;
    const delValid = delS > 0 && delS - 1 < n;
    const insValid = insS > 0 && insS - 1 - (ck + 1) < m;
    let x0;
    let del;
    if (delValid && (!insValid || delS >= insS - 1)) {
      // Deletion (preferred on ties, exactly as the forward search chose).
      x0 = delS;
      del = true;
    } else {
      x0 = insS - 1;
      del = false;
    }
    // The snake from (x0, x0 - ck) to (cx, cy): kept lines.
    if (cx > x0) rev.push({ kind: KEEP, count: cx - x0 });
    rev.push({ kind: del ? DELETE : INSERT, count: 1 });
    if (del) {
      cx = delS - 1;
      cy = delS - 1 - (ck - 1);
      ck = ck - 1;
    } else {
      cx = insS - 1;
      cy = insS - 1 - (ck + 1);
      ck = ck + 1;
    }
  }
  // d = 0: the opening snake from (0, 0) to (cx, cy).
  if (cx > 0) rev.push({ kind: KEEP, count: cx });
  rev.reverse();
  // Merge adjacent runs of one kind.
  const runs = [];
  for (const r of rev) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === r.kind) last.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  return runs;
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(out, op, parts, i) {
  out.push(op);
  out.push(parts[i]);
  if (i < parts.length - 1) out.push('\n');
  else out.push('\n%\n');
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const aT = tokenize(input.old);
  const bT = tokenize(input.new);
  const n = aT.count;
  const m = bT.count;
  const [a, b] = intern(aT.parts, n, bT.parts, m);

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const midA = a.subarray(prefix, n - suffix);
  const midB = b.subarray(prefix, m - suffix);
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...editRuns(midA, midA.length, midB, midB.length));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const aParts = aT.parts;
  const bParts = bT.parts;
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) written(out, KEEP, aParts, at);
      for (let i = 0; i < c.dels; i++) written(out, DELETE, aParts, c.o + i);
      for (let i = 0; i < c.ins; i++) written(out, INSERT, bParts, c.p + i);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) written(out, KEEP, aParts, at);
  }
  return out.join('');
}
