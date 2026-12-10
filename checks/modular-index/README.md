# The index of Φ modulo p = 29, 31, 37

Added 10 December 2026, after the archived version of paper 01. The paper proves that the reduction Φ_p of Φ is not an automorphism for every prime p > 5, and says: "We do not decide whether Φ_p is injective, surjective, or what its index is." The scripts in this folder decide it at three primes.

**Statement (exact computation; p = 29, 31, 37).** The endomorphism Φ_p of A_2(F_p) maps the centre F_p[x^p, q^p, ∂_x^p, ∂_q^p] into itself, and the induced map of centres has Jacobian determinant ±1 and degree exactly 4. Hence Φ_p is injective, it is not surjective, and the division ring of A_2(F_p) has dimension 4 over the division ring of the image. For Φ_p∘Φ_p the dimension is 16 (tower law).

This is the same number as in characteristic zero (Theorem 1 of the paper: index four on both sides). It is not a second proof of the characteristic-zero theorem, and it says nothing about primes other than the three that were run.

## How it is checked

1. `fibre_form.py` (exact over Q). With r = R = x(2 − 3xq) and y = 2 − 3xq, the images S = Φ(∂_q) and T = Φ(q) commute with R and are rewritten as differential operators in y alone, with r as a parameter. The script checks [S, T] = 1 in this form.
2. `fibre_centre.py p` (exact over F_p). Computes S^p and T^p in the fibre form. The degree of the centre map equals the degree of a map (F, G) of the plane with constant Jacobian −1.
3. `degree.py p` (exact over F_p). Finds a polynomial relation, monic of degree 4 in one fibre coordinate, satisfied by F and G; checks that it is irreducible and that the remaining fibre coordinate adds nothing. This gives degree ≤ 4, and with irreducibility, degree exactly 4.
4. `module_check.py p` (exact over F_p, no fibre model). On the p²-dimensional simple modules of A_2(F_p) at random central characters it checks the six relations, that R^p, S^p, T^p agree with steps 1–3, and it exhibits four distinct F_p-points of the centre with the same image. Since the Jacobian is ±1 everywhere, a fibre has at most as many points as the degree, so this gives degree ≥ 4 independently of step 3.

"Index of Φ_p = degree of the centre map" uses that A_2(F_p) is a free module of rank p⁴ over its centre and that Φ_p is injective and maps the centre into the centre (compare the proof of Lemma 4.1 in Lauritzen and Thomsen, arXiv:1508.02499).

## Run

```sh
bash checks/modular-index/run_all.sh 31    # also 29 and 37; about 2 minutes each, needs numpy and sympy
```

Each script ends with a line `RESULT: PASS ...`. The logs of the three runs are `run_p29.log`, `run_p31.log`, `run_p37.log`. The input is `support/01/operators.json`, the same operator file as the other checks.

## Status

Computed by an AI research agent (Anthropic Claude) directed by the author, then rebuilt by a second agent with code written from scratch (four-point fibre and quartic relation at p = 31; all scripts rerun at 29 and 37). No outside specialist has read it. The remark of Lauritzen and Thomsen on whether left and right dimensions agree for a general endomorphism (their Remark 4.4(i)) is not answered by this.
