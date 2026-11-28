// Fast makefun-diff/1 patch: byte-identical output to make.fun's reference line diff, computed
// with integer line ids and a typed-array Myers search instead of string compares and path objects.
//
// The rule (the reference's own): lines are cut after every "\n" ("\r" stays part of its line; a
// last line without "\n" is a line; the empty text has none). The common prefix, then the common
// suffix of what is left, are kept. Between them, Myers's greedy search runs d = 0, 1, 2, ... and
// each diagonal k = x - y from -d to d in steps of 2: the furthest point is one old line past the
// (d-1)-point on k - 1 (a deletion) or one new line past the (d-1)-point on k + 1 (an insertion),
// whichever lies further into the old text, the deletion when both reach the same point; a move
// past the end of either text is no candidate; from there the path keeps every equal line. The
// first path to reach both ends is the script. The patch prints a header line, then hunks with 3
// kept lines of context (runs at most 6 kept lines apart share a hunk), "=" / "-" / "+" per line,
// deletions before insertions in each change run, and "%" after a line that had no newline.

const CONTEXT = 3;
const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

/** Split a text into its lines, each keeping its "\n" (the last one without, when it has none). */
function tokenize(text) {
  const parts = text.split('\n');
  const lines = new Array(parts.length);
  let n = 0;
  for (let i = 0; i < parts.length - 1; i++) lines[n++] = parts[i] + '\n';
  const last = parts[parts.length - 1];
  if (last !== '') lines[n++] = last;
  lines.length = n;
  return lines;
}

/** Intern every distinct line of both texts to a small integer, so equality is an integer compare. */
function intern(a, b) {
  const ids = new Map();
  let next = 0;
  const ai = new Int32Array(a.length);
  const bi = new Int32Array(b.length);
  for (let i = 0; i < a.length; i++) {
    let id = ids.get(a[i]);
    if (id === undefined) { id = next++; ids.set(a[i], id); }
    ai[i] = id;
  }
  for (let i = 0; i < b.length; i++) {
    let id = ids.get(b[i]);
    if (id === undefined) { id = next++; ids.set(b[i], id); }
    bi[i] = id;
  }
  return [ai, bi];
}

/**
 * Myers's greedy search over the id arrays A (length N) and B (length M), with the reference's
 * choices, returning the edit runs [{ kind, count }] in order. V[d] holds, per diagonal k, the
 * furthest x (old lines consumed) a path of d edits reaches; the Vs are kept for backtracking.
 */
function editRuns(A, B) {
  const N = A.length;
  const M = B.length;
  if (N === 0 && M === 0) return [];
  const maxD = N + M;
  // Vs[d] is band-sized: entry k + d holds the furthest x on diagonal k (k from -d to d, step 2).
  const Vs = [];
  let foundD = -1;

  for (let d = 0; d <= maxD; d++) {
    const V = new Int32Array(2 * d + 1).fill(-1);
    const Vp = d > 0 ? Vs[d - 1] : null;
    for (let k = -d; k <= d; k += 2) {
      let x;
      if (d === 0) {
        x = 0;
      } else {
        // Deletion candidate: from diagonal k - 1, consuming one more old line.
        let xDel = -1;
        const delPrev = k - 1 >= -(d - 1) ? Vp[k - 1 + (d - 1)] : -1;
        if (delPrev >= 0 && delPrev < N) xDel = delPrev + 1;
        // Insertion candidate: from diagonal k + 1, consuming one more new line.
        let xIns = -1;
        const insPrev = k + 1 <= d - 1 ? Vp[k + 1 + (d - 1)] : -1;
        if (insPrev >= 0 && insPrev - k - 1 < M) xIns = insPrev;
        if (xDel < 0 && xIns < 0) continue;
        x = xDel >= xIns ? xDel : xIns;
      }
      let y = x - k;
      while (x < N && y < M && A[x] === B[y]) { x++; y++; }
      V[k + d] = x;
      if (x >= N && y >= M) { foundD = d; break; }
    }
    Vs.push(V);
    if (foundD >= 0) break;
  }
  if (foundD < 0) throw new Error('diff: the search ended without reaching both ends');

  // Backtrack from (N, M) to (0, 0), re-evaluating the same choice rule on each V[d - 1].
  const ops = []; // reversed: [kind, count] pairs appended from the end
  let x = N;
  let y = M;
  const pushOp = (kind) => {
    const last = ops[ops.length - 1];
    if (last && last[0] === kind) last[1]++;
    else ops.push([kind, 1]);
  };
  for (let d = foundD; d >= 1; d--) {
    const Vp = Vs[d - 1];
    const k = x - y;
    const delPrev = k - 1 >= -(d - 1) ? Vp[k - 1 + (d - 1)] : -1;
    const xDel = delPrev >= 0 && delPrev < N ? delPrev + 1 : -1;
    const insPrev = k + 1 <= d - 1 ? Vp[k + 1 + (d - 1)] : -1;
    const xIns = insPrev >= 0 && insPrev - k - 1 < M ? insPrev : -1;
    if (xDel >= xIns && xDel >= 0) {
      // Came by a deletion: snake keeps from (xDel, xDel - k) to (x, y), then the deletion itself.
      while (x > xDel) { pushOp(KEEP); x--; y--; }
      pushOp(DELETE);
      x = delPrev; y = delPrev - (k - 1);
    } else {
      while (x > xIns) { pushOp(KEEP); x--; y--; }
      pushOp(INSERT);
      x = insPrev; y = insPrev - (k + 1);
    }
  }
  while (x > 0) { pushOp(KEEP); x--; y--; }
  ops.reverse();
  return ops.map(([kind, count]) => ({ kind, count }));
}

/** A line as the patch writes it: its op, the line, and "%" on its own line when it had no newline. */
function written(op, line) {
  return line.endsWith('\n') ? op + line : op + line + '\n%\n';
}

/** makefun-diff/1 patch of input.old into input.new (the header's rule), as a string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  const [ai, bi] = intern(a, b);

  let prefix = 0;
  while (prefix < n && prefix < m && ai[prefix] === bi[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && ai[n - 1 - suffix] === bi[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  const mid = editRuns(ai.subarray(prefix, n - suffix), bi.subarray(prefix, m - suffix));
  for (const r of mid) {
    const last = runs[runs.length - 1];
    if (last && last.kind === r.kind) last.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  if (suffix > 0) {
    const last = runs[runs.length - 1];
    if (last && last.kind === KEEP) last.count += suffix;
    else runs.push({ kind: KEEP, count: suffix });
  }

  // Change runs: each a stretch of deletions and insertions between kept lines, at old line o, new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) { o += r.count; p += r.count; continue; }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) { c.dels += r.count; o += r.count; deleted += r.count; }
    else { c.ins += r.count; p += r.count; inserted += r.count; }
  }

  // Hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h && h[h.length - 1];
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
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
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}
