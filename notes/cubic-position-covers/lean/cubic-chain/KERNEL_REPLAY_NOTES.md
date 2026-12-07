# Kernel replay of the cubic chain: working notes (7 December 2026)

- 06:24 Read README.md, BUILD_RECEIPT_2026-12-07.txt, build.ps1, ORDER.txt (201 modules), the prior method in
  `claude/reviews/u4-moon-3pole-final-rebuild/` (leancheck.sh: `leanchecker --verbose <Module>`, non-fresh,
  one module at a time under the gate's lock/RAM rules, LEAN_PATH = build/ + agent3 package lib dirs) and COMPUTE.md.
- Build project (from FINISH_PLAN.md): `build.ps1 -ProjectDir conjecture-E/agent3/lean`. Same packages used here
  (mathlib, batteries, aesop, Qq, proofwidgets, plausible, LeanSearchClient, importGraph, algebraicAnalysis; Cli has no lib dir).
- `leanrun.sh` hard-codes `lake env lean`, so it cannot run leanchecker. kernel_replay.sh reproduces its rules
  (shared lock slot, >= 6 GB free, 2 h timeout) and adds: wait until no other lean-family process runs (strictly one).
  It also refreshes its lock every 5 min (the gate does not, REPORT finding 2).
- 06:25 Mistake, no harm: `leanchecker.exe --help` is not a help flag; it started a long replay of something
  (1000 CPU-s in 2 min, multithreaded). Stopped it myself after ~2.5 min (it was my process, pid 11100). Do not run
  leanchecker without a module name. Usage strings in the binary: `--fresh` (single module only), `--verbose`;
  module arguments go to `replayFromImports` (non-fresh: Lean.Kernel.Environment.replay of the module's own constants
  on top of its imports loaded from oleans).
- Versions: Lean 4.35.0-rc3, commit 470d5ce1400764999581fd26d5d72b00d990b0f4; leanchecker.exe sha256 f9e7fe92...cd6e1a (full in log).
- 06:30 Before start: no lean/lake/leanchecker process running, 14 GB free.
- 11:28 UTC (06:28 local) kernel_replay.sh started in background, log logs/kernel_replay_2026-12-07.log. Olean-list sha256 bd538352...
- First two modules PASS (76 s, 96 s). Time is mostly loading imports; leanchecker working set ~50 MB early (oleans are memory-mapped).
  Estimate ~5 h for 201 modules.
- 16:48 UTC DONE: RESULT: PASS. 201/201 rc 0, no output beyond "replaying <M>", 0 failures, never waited for another
  Lean process, free RAM at start of a module 8-17 GB. 19174 s wall. Oleans byte-identical before/after.
  Receipt: KERNEL_REPLAY_RECEIPT_2026-12-07.txt.
- Not covered: --fresh (imports of Mathlib/algebraicAnalysis/core trusted from oleans); independent kernels (lean4lean,
  Nanoda); a negative control (that leanchecker rejects a corrupted olean); statement fidelity.
