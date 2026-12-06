# A proper self-embedding of the second Weyl algebra

**Daniil Kiselev · Research preprint**

[Read the eight-page paper (PDF)](papers/01-A2-self-embedding.pdf) · [Companion hand proof](sources/01-A2-self-embedding.md) · [Lean theorem and audit](lean/Audit.lean) · [Lean index-four files](lean/index-four/PhysicalIndex.lean) · [Exact operator checker](support/01/check_operators.py)

Four polynomial differential operators define an injective, nonsurjective endomorphism of the second complex Weyl algebra. The first position generator maps to the reducible polynomial `x(2 − 3xq)`. Once the six Weyl relations hold, this factorization rules out an automorphism because the original generator is irreducible. The manuscript credits Christopher D. Long’s earlier Poisson construction using the same polynomial (arXiv:2608.23777).

## What is verified

- **Hand proofs.** Existence over ℚ and ℂ, the division-ring index four on both sides with no intermediate division ring, and the index 4ⁿ of the iterates (pages 1–5 of the paper).
- **Exact computation.** `support/01/check_operators.py` (six relations, polynomial descent, spanning identities; standard library only).
- **Lean, complex coefficients only.** `RankTwo.rankTwoCounterexample` (existence of the proper endomorphism), and, since 5 December 2026, the files in [`lean/index-four/`](lean/index-four/PhysicalIndex.lean): `data_exists` (the record `WeylSymbolData`, a hypothesis in the earlier audit, is now constructed), `indices` (the complex Weyl division ring has dimension 4 over the image on both sides) and `no_intermediate` (every unital subring between the image and the division ring is one of the two). Each prints only `propext`, `Classical.choice`, `Quot.sound` under `#print axioms`; there is no `sorry` and no `native_decide` in the chain. Recorded receipts: [`lean/index-four/receipts/`](lean/index-four/receipts).
- **Not Lean-checked:** rational coefficients, the iterates of index 4ⁿ, and the fidelity of the formal model to the intended algebra (checked by reading only). The third-party libraries (Mathlib, algebraic-analysis, pinned) are used as compiled.
- **Section 7 of the paper** (what the embedding does not give for rank one): two statements rebuilt by an independent agent with exact checks (`support/01/check_coordinates.py`, `support/01/check_fixed_fibre.py`, which need `sympy`), one statement reported from internal work and not rebuilt (it is labelled so).

Review so far is internal (AI research agents, OpenAI Codex and Anthropic Claude, directed by the author). No outside specialist has reviewed the paper or the Lean files. Independent specialist review is welcome, especially of the transfer from the commutative quartic to the division ring and of the match between the Lean model and the paper.

## Reproduce

From the repository root, run the coefficient checks with Python 3 (the first uses the standard library only; the other two need `sympy`).

```sh
python support/01/check_operators.py
python support/01/check_fixed_fibre.py
python support/01/check_coordinates.py   # several minutes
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

On the specified longitudinal fibre over $\mathbb{Q}(r)$, the note excludes globally regular Weyl generators for degree-three rational position covers, even with rational momentum twists and changes of generators. The final cyclic case uses the rational constant field. General mixed-operator constructions remain open. The paper now carries a status paragraph: the degree-three theorem over ℚ(r) also has a Lean proof in the author's research workspace (a different route from the hand proof; only the three standard axioms; not in this repository; it does not use the Lauritzen–Thomsen theorem), and nothing beyond degree three is machine-checked.

[Companion paper (PDF)](notes/cubic-position-covers/07-cubic-position-covers.pdf) · [Hand proof](notes/cubic-position-covers/07-cubic-position-covers.md) · [Ordinary-target addendum (PDF)](notes/cubic-position-covers/07-ordinary-target-addendum.pdf) · [Position descent in every degree (PDF)](notes/cubic-position-covers/07-all-degree-position-addendum.pdf) · [source](notes/cubic-position-covers/07-all-degree-position-addendum.md)
