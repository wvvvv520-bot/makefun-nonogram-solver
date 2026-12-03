# Nonogram solver

A nonogram (paint-by-numbers) solver written in plain JavaScript (run as
`main.ts` on Node 22), built for make.fun's `nonogram-solver-01-run-20261202`
bounty ("Build the best nonogram solver").

## How it works

1. **Exact line solving.** Each row and column is solved exactly with a
   forward/backward dynamic program over its block placements: every cell
   that all completions of a line agree on is forced, and a line with no
   completion is a contradiction. Lines are propagated to a fixed point
   through a work queue, so only lines whose cells changed are re-solved.
2. **Cell probing.** At the root, every unknown cell is tried both ways
   with incremental propagation (only the cell's row and column are seeded).
   A value that contradicts is ruled out; cells both trials agree on are
   forced. This cracks puzzles that line solving alone leaves almost
   entirely unknown.
3. **Search.** If probing stalls, the solver branches on the whole-line
   placements of the line with the fewest completions: each placement is
   tried with full propagation, the survivors are intersected, and the
   search recurses over the surviving completions (fewest unknowns first).
   A line with too many completions falls back to branching on a single
   unknown cell.
4. **Determinism and budgets.** Work is budgeted in line solves, never in
   wall-clock time, and the clock is never read, so two executions write
   the same bytes. A puzzle that exhausts its budget is answered with its
   partial grid (unknown cells written `.`), which is a validly formatted
   answer.

## Running

```
node main.ts
```

Reads `/input/<id>/puzzle.txt` for each instance `i001`–`i010` and writes
`/output/<id>/solution.txt` (one line per row, `#` filled, `.` empty),
creating `/output/<id>/` itself. For local testing against the kit's
practice set:

```
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

No dependencies beyond Node's built-ins, no network, no files outside
`/input`, `/output`, `/bot` and `/tmp`.

## Practice-set score

600,000 / 1,000,000 on the kit's practice set (solves i001–i006; i007–i010
unsolved). The house baseline (`line-guess` 1.0.0) scores 200,000 on the
same set. Runtime on the practice set is about 14 s of the 60 s wall
budget on this machine, with the whole-set work budget capping the
unsolved puzzles.

## License

MIT (see LICENSE).
