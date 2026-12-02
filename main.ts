// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Pure TypeScript (erasable syntax), Node built-ins only, no dependencies.
// Strategy: exact DP line solving to a fixed point, probing of the most
// constrained line at shallow depth, then depth-first search branching on
// whole-line placements (falling back to a single cell). All budgets count
// WORK (nodes / line solves), never the wall clock, so two runs are
// byte-identical. Any puzzle that exhausts its budget still gets a
// format-valid answer (unknown cells written as '.').
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budgets (deterministic; no clock reads anywhere).
// LINE_SOLVE_BUDGET is the per-puzzle TOTAL across the root probe and all
// attempts; NODE_BUDGET is per attempt. Sized so the whole 10-puzzle run
// stays near a third of the 60 s wall on this machine.
const NODE_BUDGET = 3000;
const LINE_SOLVE_BUDGET = 120000;
const MAX_ATTEMPTS = 2;
const PLACEMENT_CAP = 8;
const PROBE_MAX_DEPTH = 0;
const PROBE_MAX_PASSES = 4;
const PROBE_LITE_MAX_ITERS = 2;
const PROBE_LINE_BUDGET = 60000;
const TRIAL_LINE_CAP = 300;
const ENUM_STEP_CAP = 20000;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const head = (lines[0] ?? '0 0').trim().split(/\s+/);
  const width = Number(head[0]);
  const height = Number(head[1]);
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < height; y++) {
    const s = (lines[1 + y] ?? '0').trim();
    rows.push(s === '0' || s === '' ? [] : s.split(/\s+/).map(Number));
  }
  for (let x = 0; x < width; x++) {
    const s = (lines[1 + height + x] ?? '0').trim();
    cols.push(s === '0' || s === '' ? [] : s.split(/\s+/).map(Number));
  }
  return { width, height, rows, cols };
}

function lineClueOf(cells: Int8Array): number[] {
  const out: number[] = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(puzzle: Puzzle, grid: Int8Array): boolean {
  const { width: W, height: H, rows, cols } = puzzle;
  const buf = new Int8Array(Math.max(W, H));
  const same = (a: number[], b: number[]): boolean =>
    a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) buf[x] = grid[y * W + x];
    if (!same(lineClueOf(buf.subarray(0, W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) buf[y] = grid[y * W + x];
    if (!same(lineClueOf(buf.subarray(0, H)), cols[x])) return false;
  }
  return true;
}

type PropStatus = 'solved' | 'stuck' | 'contradiction' | 'budget';

class Solver {
  readonly W: number;
  readonly H: number;
  readonly rows: number[][];
  readonly cols: number[][];
  nodes = 0;
  lineSolves = 0;
  budgetOut = false;
  finalNodes = 0;
  finalLineSolves = 0;
  rootUnknown = 0;
  attempt = 0;
  rootProbed = false;
  lineCap = LINE_SOLVE_BUDGET;

  // Scratch buffers, sized once.
  private pbE: Int32Array;
  private pbF: Int32Array;
  private fwd: Uint8Array;
  private bwd: Uint8Array;
  private canEmpty: Uint8Array;
  private fillMark: Int32Array;
  private lineBuf: Int8Array;
  private lineOut: Int8Array;

  constructor(puzzle: Puzzle) {
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.rows = puzzle.rows;
    this.cols = puzzle.cols;
    const maxLen = Math.max(this.W, this.H);
    let maxK = 0;
    for (const c of [...this.rows, ...this.cols]) if (c.length > maxK) maxK = c.length;
    this.pbE = new Int32Array(maxLen + 1);
    this.pbF = new Int32Array(maxLen + 1);
    this.fwd = new Uint8Array((maxK + 1) * (maxLen + 1));
    this.bwd = new Uint8Array((maxK + 1) * (maxLen + 2));
    this.canEmpty = new Uint8Array(maxLen);
    this.fillMark = new Int32Array(maxLen + 1);
    this.lineBuf = new Int8Array(maxLen);
    this.lineOut = new Int8Array(maxLen);
  }

  // Exact line solve: every arrangement of `clue` consistent with `line`
  // is weighed; cells all arrangements agree on are written to `out`.
  // Returns false when no arrangement fits (contradiction).
  solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
    const L = line.length;
    const k = clue.length;
    const pbE = this.pbE;
    const pbF = this.pbF;
    pbE[0] = 0;
    pbF[0] = 0;
    for (let i = 0; i < L; i++) {
      pbE[i + 1] = pbE[i] + (line[i] === EMPTY ? 1 : 0);
      pbF[i + 1] = pbF[i] + (line[i] === FILLED ? 1 : 0);
    }

    const W1 = L + 1;
    const fwd = this.fwd;
    fwd.fill(0, 0, (k + 1) * W1);
    for (let i = 0; i <= L; i++) fwd[i] = pbF[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && pbE[i] - pbE[s] === 0) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;

    const W2 = L + 2;
    const bwd = this.bwd;
    bwd.fill(0, 0, (k + 1) * W2);
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = pbF[L] - pbF[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && pbE[e] - pbE[i] === 0) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }

    const canEmpty = this.canEmpty;
    canEmpty.fill(0, 0, L);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    const fillMark = this.fillMark;
    fillMark.fill(0, 0, L + 1);
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (pbE[s + len] - pbE[s] !== 0) continue;
        const left =
          j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right =
          j === k - 1
            ? bwd[k * W2 + e] === 1
            : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  // Line solving to a fixed point on `grid` (changed in place), starting
  // from the dirty lines given (all of them by default).
  propagate(
    grid: Int8Array,
    dirtyRows?: Uint8Array,
    dirtyCols?: Uint8Array,
    cap: number = Infinity,
  ): PropStatus {
    const { W, H } = this;
    // Clone: callers reuse one dirty set across sibling branches, and this
    // routine clears flags as it processes lines.
    const rowDirty = dirtyRows ? dirtyRows.slice() : new Uint8Array(H).fill(1);
    const colDirty = dirtyCols ? dirtyCols.slice() : new Uint8Array(W).fill(1);
    const rowBuf = this.lineBuf;
    const rowOut = this.lineOut;
    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          rowBuf[x] = grid[y * W + x];
          if (rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.lineSolves > Math.min(cap, this.lineCap)) {
          // A trial-local cap stops this trial only (its partial grid stays
          // valid); the per-puzzle cap ends the whole search.
          if (Math.min(cap, this.lineCap) >= this.lineCap) this.budgetOut = true;
          return 'budget';
        }
        if (!this.solveLine(rowBuf.subarray(0, W), this.rows[y], rowOut)) {
          return 'contradiction';
        }
        for (let x = 0; x < W; x++) {
          if (rowOut[x] !== rowBuf[x]) {
            grid[y * W + x] = rowOut[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          rowBuf[y] = grid[y * W + x];
          if (rowBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.lineSolves > Math.min(cap, this.lineCap)) {
          if (Math.min(cap, this.lineCap) >= this.lineCap) this.budgetOut = true;
          return 'budget';
        }
        if (!this.solveLine(rowBuf.subarray(0, H), this.cols[x], rowOut)) {
          return 'contradiction';
        }
        for (let y = 0; y < H; y++) {
          if (rowOut[y] !== rowBuf[y]) {
            grid[y * W + x] = rowOut[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return verify({ width: W, height: H, rows: this.rows, cols: this.cols }, grid)
      ? 'solved'
      : 'contradiction';
  }

  private unknownInLine(grid: Int8Array, isRow: boolean, idx: number): number {
    const { W, H } = this;
    let n = 0;
    if (isRow) {
      for (let x = 0; x < W; x++) if (grid[idx * W + x] === UNKNOWN) n++;
    } else {
      for (let y = 0; y < H; y++) if (grid[y * W + idx] === UNKNOWN) n++;
    }
    return n;
  }

  // The line (row or column) with the fewest unknown cells (> 0). Ties
  // break by attempt, so a restart searches a different path.
  private mostConstrainedLine(grid: Int8Array): { isRow: boolean; idx: number; n: number } {
    const { W, H } = this;
    let best = { isRow: true, idx: 0, n: Infinity };
    const better = this.attempt % 2 === 0
      ? (n: number): boolean => n > 0 && n < best.n
      : (n: number): boolean => n > 0 && n <= best.n;
    for (let y = 0; y < H; y++) {
      const n = this.unknownInLine(grid, true, y);
      if (better(n)) best = { isRow: true, idx: y, n };
    }
    for (let x = 0; x < W; x++) {
      const n = this.unknownInLine(grid, false, x);
      if (better(n)) best = { isRow: false, idx: x, n };
    }
    return best;
  }

  // Trial: copy the grid, set one cell, propagate from that cell's lines.
  // The trial's propagation is capped: a capped trial reports 'stuck' and
  // its partial grid stays valid (every cell it set is forced).
  private trial(grid: Int8Array, cell: number, value: number): { grid: Int8Array; status: PropStatus } {
    const { W, H } = this;
    const g = grid.slice();
    g[cell] = value;
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    let status = this.propagate(g, dr, dc, this.lineSolves + TRIAL_LINE_CAP);
    if (status === 'budget' && !this.budgetOut) status = 'stuck';
    return { grid: g, status };
  }

  // Probing at the root: try every unknown cell both ways. A value that
  // contradicts is ruled out; cells both trials agree on are set. Adaptive:
  // a pass that fixes almost nothing stops the probe (the budget is worth
  // more in search), and a pass that fixes nothing in its first 1024 cells
  // aborts mid-pass. Bounded by PROBE_LINE_BUDGET line solves; on
  // exhaustion it stops and the search continues from the partially
  // probed grid.
  probe(grid: Int8Array, dirtyRows?: Uint8Array, dirtyCols?: Uint8Array): PropStatus {
    for (let pass = 0; pass < PROBE_MAX_PASSES; pass++) {
      const unknownBefore = this.countUnknown(grid);
      const r0 = pass === 0 ? this.propagate(grid, dirtyRows, dirtyCols) : this.propagate(grid);
      if (r0 !== 'stuck') return r0;
      if (this.lineSolves > PROBE_LINE_BUDGET) return 'stuck';
      let moved = false;
      let fixed = 0;
      let processed = 0;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        processed++;
        if ((processed & 255) === 0) {
          if (this.lineSolves > PROBE_LINE_BUDGET) return 'stuck';
          if (processed >= 1024 && fixed === 0) return 'stuck';
        }
        const a = this.trial(grid, cell, FILLED);
        if (this.budgetOut) return 'budget';
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        const b = this.trial(grid, cell, EMPTY);
        if (this.budgetOut) return 'budget';
        if (b.status === 'solved' && a.status === 'contradiction') {
          grid.set(b.grid);
          return 'solved';
        }
        if (a.status === 'contradiction' && b.status === 'contradiction') {
          return 'contradiction';
        }
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          moved = true;
          fixed++;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          moved = true;
          fixed++;
        } else {
          let changed = false;
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
          if (changed) {
            moved = true;
            fixed++;
            const r = this.propagate(grid);
            if (this.budgetOut) return 'budget';
            if (r !== 'stuck') return r;
          }
        }
      }
      if (!moved) return 'stuck';
      // Adaptive stop: a pass that fixed almost nothing is not worth another.
      const unknownAfter = this.countUnknown(grid);
      const fixedThisPass = unknownBefore - unknownAfter;
      if (fixedThisPass < Math.max(10, unknownBefore * 0.02)) return 'stuck';
    }
    return this.propagate(grid);
  }

  // Probe-line: try EVERY unknown cell of the most constrained line both
  // ways (capped at 48 cells). Stronger than probing one cell: any forced
  // cell on the tightest line is found, which prunes blind branching.
  // Called at every deeper search node.
  probeLine(grid: Int8Array): 'solved' | 'contradiction' | 'budget' | 'changed' | 'none' {
    const { W, H } = this;
    const { isRow, idx } = this.mostConstrainedLine(grid);
    const cells: number[] = [];
    if (isRow) {
      for (let x = 0; x < W; x++) {
        if (grid[idx * W + x] === UNKNOWN) cells.push(idx * W + x);
      }
    } else {
      for (let y = 0; y < H; y++) {
        if (grid[y * W + idx] === UNKNOWN) cells.push(y * W + idx);
      }
    }
    if (cells.length === 0) return 'none';
    let changedAny = false;
    for (const cell of cells.slice(0, 48)) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = this.trial(grid, cell, FILLED);
      if (this.budgetOut) return 'budget';
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = this.trial(grid, cell, EMPTY);
      if (this.budgetOut) return 'budget';
      if (b.status === 'solved' && a.status === 'contradiction') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction' && b.status === 'contradiction') {
        return 'contradiction';
      }
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        changedAny = true;
      } else if (b.status === 'contradiction') {
        grid.set(a.grid);
        changedAny = true;
      } else {
        let changed = false;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
            grid[i] = a.grid[i];
            changed = true;
          }
        }
        if (changed) {
          changedAny = true;
          const r = this.propagate(grid);
          if (this.budgetOut) return 'budget';
          if (r === 'solved') return 'solved';
          if (r === 'contradiction') return 'contradiction';
        }
      }
    }
    return changedAny ? 'changed' : 'none';
  }

  // All placements of one line consistent with its known cells, as arrays of
  // block start positions. Returns null when there are more than `cap`.
  private enumeratePlacements(
    line: Int8Array,
    clue: number[],
    cap: number,
  ): number[][] | null {
    const L = line.length;
    const k = clue.length;
    const out: number[][] = [];
    const starts: number[] = [];
    let steps = 0;
    // suffix minimum length needed for blocks j..k-1 (block + separator each).
    const suffixMin = new Int32Array(k + 1);
    for (let j = k - 1; j >= 0; j--) suffixMin[j] = suffixMin[j + 1] + clue[j] + 1;
    const rec = (j: number, pos: number): boolean => {
      if (++steps > ENUM_STEP_CAP) return false;
      if (out.length > cap) return false;
      if (j === k) {
        for (let i = pos; i < L; i++) if (line[i] === FILLED) return true;
        out.push(starts.slice());
        return true;
      }
      const len = clue[j];
      const lastStart = L - suffixMin[j] + 1;
      for (let s = pos; s <= lastStart; s++) {
        let ok = true;
        for (let i = pos; i < s; i++) if (line[i] === FILLED) { ok = false; break; }
        if (!ok) break;
        for (let i = s; i < s + len; i++) if (line[i] === EMPTY) { ok = false; break; }
        if (!ok) continue;
        if (j < k - 1) {
          if (s + len < L && line[s + len] === FILLED) continue;
        }
        starts.push(s);
        if (!rec(j + 1, s + len + 1)) return false;
        starts.pop();
      }
      return true;
    };
    if (!rec(0, 0)) return null;
    return out;
  }

  // Apply one placement to a line inside `grid` (the whole line is fixed).
  private applyPlacement(grid: Int8Array, isRow: boolean, idx: number, starts: number[], clue: number[]): void {
    const { W, H } = this;
    const len = isRow ? W : H;
    const filled = new Uint8Array(len);
    for (let j = 0; j < clue.length; j++) {
      for (let i = 0; i < clue[j]; i++) filled[starts[j] + i] = 1;
    }
    for (let i = 0; i < len; i++) {
      const cell = isRow ? idx * W + i : i * W + idx;
      grid[cell] = filled[i] ? FILLED : EMPTY;
    }
  }

  private readLine(grid: Int8Array, isRow: boolean, idx: number, buf: Int8Array): void {
    const { W, H } = this;
    if (isRow) for (let x = 0; x < W; x++) buf[x] = grid[idx * W + x];
    else for (let y = 0; y < H; y++) buf[y] = grid[y * W + idx];
  }

  dfs(
    grid: Int8Array,
    depth: number,
    dirtyRows?: Uint8Array,
    dirtyCols?: Uint8Array,
  ): Int8Array | null {
    if (this.budgetOut || this.nodes >= NODE_BUDGET) {
      this.budgetOut = true;
      return null;
    }
    this.nodes++;
    let status: PropStatus;
    if (depth <= PROBE_MAX_DEPTH && !this.rootProbed) {
      status = this.probe(grid, dirtyRows, dirtyCols);
      if (depth === 0) {
        this.rootUnknown = this.countUnknown(grid);
        this.rootProbed = true;
      }
    } else {
      status = this.propagate(grid, dirtyRows, dirtyCols);
    }
    if (status === 'solved') return grid;
    if (status === 'contradiction' || status === 'budget') return null;

    // Probe the most constrained line at every deeper node: any forced cell
    // on the tightest line is found, which prunes most blind branching.
    if (depth > PROBE_MAX_DEPTH) {
      for (let it = 0; it < PROBE_LITE_MAX_ITERS; it++) {
        const pr = this.probeLine(grid);
        if (pr === 'solved') return grid;
        if (pr === 'contradiction' || pr === 'budget') return null;
        if (pr === 'none') break;
      }
      if (this.countUnknown(grid) === 0) {
        return verify(
          { width: this.W, height: this.H, rows: this.rows, cols: this.cols },
          grid,
        )
          ? grid
          : null;
      }
    }

    const { W, H } = this;
    const { isRow, idx } = this.mostConstrainedLine(grid);
    const clue = isRow ? this.rows[idx] : this.cols[idx];
    const len = isRow ? W : H;
    const line = new Int8Array(len);
    this.readLine(grid, isRow, idx, line);
    const placements = this.enumeratePlacements(line, clue, PLACEMENT_CAP);
    if (placements !== null && placements.length > 0) {
      // A placed line dirties its own line plus every crossing line.
      const dr = new Uint8Array(H);
      const dc = new Uint8Array(W);
      if (isRow) {
        dr[idx] = 1;
        dc.fill(1);
      } else {
        dr.fill(1);
        dc[idx] = 1;
      }
      // Odd attempts try placements in reverse order (a different path).
      const ordered = this.attempt % 2 === 0 ? placements : [...placements].reverse();
      for (const starts of ordered) {
        const g = grid.slice();
        this.applyPlacement(g, isRow, idx, starts, clue);
        const r = this.dfs(g, depth + 1, dr, dc);
        if (r !== null) return r;
        if (this.budgetOut) return null;
      }
      return null;
    }
    // Too many placements: branch on the first unknown cell of the line.
    let cell = -1;
    if (isRow) {
      for (let x = 0; x < W; x++) {
        if (grid[idx * W + x] === UNKNOWN) { cell = idx * W + x; break; }
      }
    } else {
      for (let y = 0; y < H; y++) {
        if (grid[y * W + idx] === UNKNOWN) { cell = y * W + idx; break; }
      }
    }
    if (cell < 0) return null;
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    // Odd attempts try EMPTY first (a different search path).
    const values = this.attempt % 2 === 0 ? [FILLED, EMPTY] : [EMPTY, FILLED];
    for (const v of values) {
      const g = grid.slice();
      g[cell] = v;
      const r = this.dfs(g, depth + 1, dr, dc);
      if (r !== null) return r;
      if (this.budgetOut) return null;
    }
    return null;
  }

  private countUnknown(grid: Int8Array): number {
    let n = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
    return n;
  }

  solve(): { grid: Int8Array; solved: boolean } {
    // Settle the root once (line solving + full probing); every attempt
    // restarts the search from this settled grid, so the probe is paid
    // for a single time.
    const base = new Int8Array(this.W * this.H);
    const settled = this.probe(base);
    this.rootUnknown = this.countUnknown(base);
    this.rootProbed = true;
    if (settled === 'solved') return { grid: base, solved: true };
    if (settled === 'contradiction') return { grid: base, solved: false };
    // Deterministic restarts: each attempt searches a different path
    // (value order, placement order, tie-breaking). The per-puzzle
    // line-solve budget is shared, so a later attempt only runs while
    // budget remains.
    for (let attempt = 0; attempt < MAX_ATTEMPTS; attempt++) {
      if (this.lineSolves >= this.lineCap) break;
      this.attempt = attempt;
      this.nodes = 0;
      this.budgetOut = false;
      const result = this.dfs(base.slice(), 0);
      this.finalNodes = this.nodes;
      this.finalLineSolves = this.lineSolves;
      if (result !== null) return { grid: result, solved: true };
    }
    // Budget out or search exhausted without a solution: return the best
    // effort grid (line-solved partial), still format-valid.
    const partial = new Int8Array(this.W * this.H);
    this.lineSolves = 0;
    this.lineCap = Infinity;
    this.budgetOut = false;
    this.nodes = 0;
    this.propagate(partial);
    return { grid: partial, solved: false };
  }
}

function gridToText(puzzle: Puzzle, grid: Int8Array): string {
  const { width: W, height: H } = puzzle;
  const rows: string[] = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle);
  const { grid } = solver.solve();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridToText(puzzle, grid));
}
