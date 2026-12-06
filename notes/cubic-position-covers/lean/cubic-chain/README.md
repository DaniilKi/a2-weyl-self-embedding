# Self-contained copy of the Lean chain behind `CubicDescentAssembly.original_cubic_no_regeneration` (paper 07)

Assembled 6 December 2026 by the hardening unit a2-01-07. Nothing in the research folders was modified.

## What is here
- `src/`: the 201 Lean files that the theorem imports (transitive closure of `DescentOriginalCubicAudit.lean` inside the workspace), flat, byte-identical to their originals (`SOURCES.tsv` gives original path, sha256 prefix, size; the column `identical_to_copy` is True for every row). They came from three workspace folders: `research/astra-dec05/cubic-descent`, `research/astra-dec05/rank-two/birational-bridge` and `conjecture-E/agent3/lean`.
- `ORDER.txt`: a valid compilation order (dependencies first). Checked: every import of every file is either one of the 201 files, earlier in the order, or a Mathlib (148 imports) or `AlgebraicAnalysis` (17 imports) module. No other external dependency. No `sorry`, `native_decide` or `axiom` occurs in the text of any of the 201 files.
- `build.ps1`: compiles the 201 modules in order with `lean -j 1` against a built Mathlib + algebraicAnalysis project; writes only oleans and logs under this folder. `lakefile-snippet.toml`: how to add the chain as a `lean_lib` to the publication repository (`lake build CubicChain`).
- Entry file `src/DescentOriginalCubicAudit.lean` restates the theorem as `rational_cubic_twisted_field_exclusion` and prints `#print axioms` for it, for its restatement and for ten dependency declarations (twelve declarations in all).

## Pins
Lean `leanprover/lean4:v4.35.0-rc3`; Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`; algebraicAnalysis (https://github.com/itpplasma/algebraic-analysis) `22b3946c0cfc13960cd238319acea76ae0d5f168`.

## What was run (6 December 2026)
1. Replay of the entry file against the existing compiled modules of the workspace (the previously built oleans of all 201 modules): `../CubicAuditReplay.out`, EXIT=0, twelve `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`; includes `CubicDescentAssembly.original_cubic_no_regeneration`. An earlier replay with the same result is in `claude/papers/01-07-a2/checks/replay_cubic_audit.log`.
2. A from-source rebuild of the 201 modules in this folder was started (`build.ps1`; its partial products, the oleans of six modules and the logs, are kept in `../superseded/cubic-chain-partial-build/` and are not part of the bundle); six modules (up to `WeylSpecialization`) compiled (60 to 150 s each), then the machine ran out of memory (`std::bad_alloc`), which is a resource failure and not a Lean error. The full rebuild (estimated 201 modules x 1 to 3 minutes, about 4 to 8 hours single-threaded) is NOT done and is listed in `../../DEFERRED_HEAVY.md`. Until it is run, the statement "rebuilt from source" applies to six modules only.

## Replay
Cheap (a few minutes, loads the existing oleans): see `../CubicAuditReplay.lean` and the LEAN_PATH given in `../../NOTES.md`.
Full (heavy, one process at a time, nothing else running): `powershell -File build.ps1` (resumable with `-From <module>`), then compile `src/DescentOriginalCubicAudit.lean` with `LEAN_PATH` containing `build/` and the package build directories.

## Trust boundary
Trusted: the Lean 4 kernel and compiler, the pinned Mathlib and algebraicAnalysis (compiled, not re-audited), and the fidelity of the statement to the paper (see `../../FIDELITY.md`, section on paper 07). Not covered: any Lean statement beyond degree three; the field is `Q(r)` with `Q` the rational numbers (the paper's main theorem is also over `Q`; the all-degree hand theorem over every field of characteristic zero has no Lean counterpart); the hand proof of the paper is a different route (see FIDELITY.md). Independent kernel replay (lean4lean, Nanoda) has not been done for the final theorem.
