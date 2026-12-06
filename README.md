# A proper self-embedding of the second Weyl algebra

[Cubic position covers, ordinary-target addendum](notes/cubic-position-covers/07-ordinary-target-addendum.pdf).

**Daniil Kiselev · Research preprint**

[Read the five-page paper (PDF)](papers/01-A2-self-embedding.pdf) · [Companion hand proof](sources/01-A2-self-embedding.md) · [Lean theorem and audit](lean/Audit.lean) · [Exact operator checker](support/01/check_operators.py)

Four polynomial differential operators define an injective, nonsurjective endomorphism of the second complex Weyl algebra. The first position generator maps to the reducible polynomial `x(2 − 3xq)`. Once the six Weyl relations hold, this factorization rules out an automorphism because the original generator is irreducible. The manuscript credits Christopher D. Long’s earlier Poisson construction using the same polynomial.

## What is verified

The Lean theorem `RankTwo.rankTwoCounterexample` establishes existence of the proper endomorphism over the complex numbers. The Python checker independently computes the six relations, polynomial descent, and four identities used in the spanning argument.

Pages 4–5 of the paper prove that the image in the quotient division ring has index four on both sides and admits no proper intermediate division ring. The [Lean power-basis audit](lean/PowerBasisAudit.lean) makes the scope precise: the specialization takes `WeylSymbolData` as input. The paper supplies the symbol and basis arguments for that input. Independent specialist review is welcome, especially of this transfer from the commutative quartic to the division ring.

## Reproduce

From the repository root, run the coefficient checks with Python 3 (standard library only).

```sh
python support/01/check_operators.py
```

With Git and elan installed, run the following in a shell. The Lean version and dependency revisions are pinned under `lean/`.

```sh
cd lean
lake build
lake env lean Audit.lean
lake env lean PowerBasisAudit.lean
```

[LaTeX source](sources/01-A2-self-embedding.tex) · [Recorded kernel audit](lean/ExternalAudit.txt) · [Recorded power-basis audit](lean/PowerBasisAudit.txt)

## Companion note on degree three

On the specified longitudinal fibre over $\mathbb{Q}(r)$, the note excludes globally regular Weyl generators for degree-three rational position covers, even with rational momentum twists and changes of generators. The final cyclic case uses the rational constant field. General mixed-operator constructions remain open. [Companion paper (PDF)](notes/cubic-position-covers/07-cubic-position-covers.pdf) · [Hand proof](notes/cubic-position-covers/07-cubic-position-covers.md)
