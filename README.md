[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/hotlinebro/nonogram-solver-01-run-20261202-8ccd02/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/hotlinebro/nonogram-solver-01-run-20261202-8ccd02/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram Solver

A fast, deterministic nonogram solver in pure TypeScript (Node 22, no dependencies) for the make.fun bounty **nonogram-solver-01-run-20261202**.

## How it works

- **Exact line solving** — forward/backward dynamic programming weighs every placement of a line's blocks against its clue and fixes the cells all placements agree on, propagated row/column to a fixed point.
- **Probing** — at shallow search depth, every unknown cell of the most constrained line is tried both ways; a value that contradicts is ruled out and cells both trials agree on are fixed.
- **Search** — depth-first search branching on whole-line placements of the most constrained line (falling back to a single cell when a line has too many placements), stopping at the first grid that satisfies every clue.
- **Deterministic by construction** — all budgets count work (search nodes / line solves), never the wall clock, so two runs produce byte-identical output.

## Layout

- `main.ts` — the whole solver; run as `node main.ts` with `MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` (defaults `/input` and `/output`).

## License

MIT
