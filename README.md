# A proper self-embedding of the second Weyl algebra

Archived on Zenodo: paper 01, [doi:10.5281/zenodo.24897505](https://doi.org/10.5281/zenodo.24897505).

**Daniil Kiselev · Research preprint**

[Read the twelve-page paper (PDF)](papers/01-A2-self-embedding.pdf) · [LaTeX source](sources/01-A2-self-embedding.tex) · [Model fidelity notes](FIDELITY.md) · [Lean theorem and audit](lean/Audit.lean) · [Lean index-four files](lean/index-four/PhysicalIndex.lean) · [Exact operator checker](support/01/check_operators.py) · [Exact checks](checks/)

Four polynomial differential operators define an injective, nonsurjective endomorphism of the second complex Weyl algebra. The first position generator maps to the reducible polynomial `x(2 − 3xq)`. Once the six Weyl relations hold, this factorization rules out an automorphism because the original generator is irreducible. The manuscript credits Christopher D. Long’s earlier Poisson construction using the same polynomial (arXiv:2608.23777).

## What is verified

- **Hand proofs.** Existence over Q and C; index four on both sides with no intermediate division ring over every field of characteristic zero (checked by reading for fields other than C); Propositions 2, 4 and 5 of the paper.
- **Exact computation.** `support/01/check_operators.py`, `check_fixed_fibre.py`, `check_coordinates.py`; and in [`checks/`](checks/) (run `bash checks/run_all.sh`, about 30 minutes, needs `sympy`): `r2_rebuild_operators.py` (builds S, T, D from the paper's formulas and checks the six brackets, polynomiality and the denominators), `r2_fibre_numeric.py`, `check_fibre_order.py`, `check_order_zero_action.py` (basis calculation of Proposition 2), `check_paper_vs_lean_tables.py` (paper formulas against the Lean tables).
- **Lean.** Existence and properness over Q and over every subfield of C (`RationalBaseChange.lean`); the model-fidelity statements, the division-ring layer, the product lemma and the tensor lemma (`Fidelity.lean`, `lean/index-four/FidelityFractions.lean`, `LndProduct.lean`, `TensorExtension.lean`); indices, absence of intermediate rings and indices 4^n of the iterates over C only (`lean/index-four/`). Each prints only `propext`, `Classical.choice`, `Quot.sound` (or a subset) under `#print axioms`; no `sorry`, no `native_decide`. Each new file has its compiler output next to it (`<File>.out`). There is no independent kernel replay except the older receipt for `rankTwoCounterexample` ([`lean/ExternalAudit.txt`](lean/ExternalAudit.txt)). Older receipts: [`lean/index-four/receipts/`](lean/index-four/receipts). The files added in the hardened revision are wired into `lean/lakefile.toml` but `lake build` was not rerun for them; each was compiled once, as a single file, with the pinned toolchain.
- **Not Lean-checked:** indices over Q; the identification of the Lean operators Hw, Kw, Zw with the paper's H, K_0, Z (compared by `checks/check_paper_vs_lean_tables.py`); Proposition 2 (apart from step 0), Proposition 3, the index part of Proposition 4 and Proposition 5; the fidelity of the model (read, see [`FIDELITY.md`](FIDELITY.md)). The third-party libraries (Mathlib, algebraic-analysis, pinned) are used as compiled.
- **Section 7 of the paper** (what the embedding does not give for rank one): exact checks `support/01/check_coordinates.py`, `support/01/check_fixed_fibre.py` (need `sympy`); one statement reported from internal work and not rebuilt (it is labelled so).

Review so far is internal (AI research agents, OpenAI Codex and Anthropic Claude, directed by the author): Proposition 2 was rebuilt by a second agent, by a fresh referee agent and by a third agent; Proposition 4 by a fresh referee agent and by a third agent; Proposition 5 was found by the third agent and read by one further agent, and has not been checked by anyone else. No outside specialist has reviewed the paper or the Lean files. Independent specialist review is welcome, especially of the transfer from the commutative quartic to the division ring and of the match between the Lean model and the paper.

## Added after the archived version: the index modulo p

The paper leaves open whether the reduction Φ_p is injective and what its index is. An exact computation added on 10 December 2026 decides this at p = 29, 31 and 37: Φ_p is injective, and the division ring of A_2(F_p) has dimension 4 over that of the image, the same number as in characteristic zero. See [`checks/modular-index/`](checks/modular-index/README.md) (`bash checks/modular-index/run_all.sh 31`, about 2 minutes, needs `numpy` and `sympy`). It was rebuilt by a second AI agent with its own code and has not been read by an outside specialist. Other primes were not run. The Zenodo record and the PDF are unchanged.

## Reproduce

From the repository root, run the coefficient checks with Python 3 (the first uses the standard library only; the other two need `sympy`).

```sh
python support/01/check_operators.py
python support/01/check_fixed_fibre.py
python support/01/check_coordinates.py   # several minutes
bash checks/run_all.sh                   # about 30 minutes, needs sympy
```

With Git and elan installed, run the following in a shell. The Lean version and dependency revisions are pinned under `lean/`.

```sh
cd lean
lake build
lake build IndexFour          # the twenty index-four modules; ends with the three axiom lines of PhysicalIndex
lake env lean Audit.lean
lake env lean PowerBasisAudit.lean
```

[LaTeX source](sources/01-A2-self-embedding.tex) · [Recorded kernel audit](lean/ExternalAudit.txt) · [Recorded power-basis audit](lean/PowerBasisAudit.txt)

## Companion note on degree three

On the specified longitudinal fibre over $\mathbb{Q}(r)$, the note excludes globally regular Weyl generators for degree-three rational position covers, even with rational momentum twists and changes of generators. The final cyclic case uses the rational constant field. General mixed-operator constructions remain open. The note carries a status paragraph: the degree-three theorem over ℚ(r) has a Lean proof by a different route from the hand proof (only the three standard axioms; the 201-module chain is in [`notes/cubic-position-covers/lean/cubic-chain/`](notes/cubic-position-covers/lean/cubic-chain/README.md), all 201 modules compiled from source on 7 December 2026 with the standard Lean toolchain and then replayed through the kernel checker `leanchecker` in non-fresh mode, which uses the same kernel as the compiler, so not a check by an independent kernel); it does not use the Lauritzen–Thomsen theorem. The all-degree addendum has three counting lemmas in Lean ([`AllDegreeTensorBound.lean`](notes/cubic-position-covers/lean/AllDegreeTensorBound.lean)); nothing else beyond degree three is machine-checked. Review is internal (AI research agents); no outside specialist.

[Companion paper (PDF)](notes/cubic-position-covers/07-cubic-position-covers.pdf) · [Hand proof](notes/cubic-position-covers/07-cubic-position-covers.md) · [Ordinary-target addendum (PDF)](notes/cubic-position-covers/07-ordinary-target-addendum.pdf) · [Position descent in every degree (PDF)](notes/cubic-position-covers/07-all-degree-position-addendum.pdf) · [source](notes/cubic-position-covers/07-all-degree-position-addendum.md)
