"""Round 2 (a2-01-07): third exact check of the basis calculation behind Proposition 2, step 3 (order-zero part of the fibre algebra).
Different from check_fibre_order.py (left coefficients, a symbolic) and check_order_zero_action.py / referee ref_fibre_leading.py:
here the algebra Lambda = K[y^{+-1}][H; a d/dy] is implemented with RIGHT-ordered monomials H^k y^j (H to the left of y),
the Laurent exponent j in Z, and NUMERIC a in {1, 2, -3, 5/7} (Fractions).  Relation: [H,y]=a, i.e. f H = H f - a f'.
Objects (paper, section 1): m=1/y, Z = m(H^2-1), K0 = H + a m/2, A = Z^2 + 24 K0, B = Z A + 12 H Z + 216 y, J = B^2 - A^3 + 432 A.
Checks for each a: [A,B]=5184 a; ord A=4, ord B=6, ord J=3 with top coefficients y^-2, y^-3, 1728;
A^i B^e J^j (i<=3, e<=1, j<=3) has order 4i+6e+3j and top term 1728^j y^(-2i-3e) H^(4i+6e+3j);
and the pairs (order, -y-exponent) are pairwise distinct (checked on the full range, and the arithmetic reason (3j = N-2M, e = M mod 2) is
verified on i,j < 200).  Ends PASS/FAIL."""
import sys
from fractions import Fraction
from math import comb

def ffall(n, s):
    r = 1
    for t in range(s): r *= (n - t)
    return r

def mul(P, Q, a):
    R = {}
    for (k, j), c in P.items():
        for (l, n), d in Q.items():
            # H^k y^j H^l y^n = sum_s C(l,s) (-a)^s j(j-1)..(j-s+1) H^{k+l-s} y^{j-s+n}
            for s in range(l + 1):
                f = ffall(j, s)
                if f == 0: continue
                co = comb(l, s) * (-a) ** s * f * c * d
                key = (k + l - s, j - s + n)
                R[key] = R.get(key, 0) + co
    return {k: v for k, v in R.items() if v != 0}

def add(P, Q, c=1):
    R = dict(P)
    for k, v in Q.items():
        R[k] = R.get(k, 0) + c * v
    return {k: v for k, v in R.items() if v != 0}

def sc(c, P): return {k: c * v for k, v in P.items()} if c else {}
def top(P):
    N = max(k for k, j in P)
    return N, {j: v for (k, j), v in P.items() if k == N}

ok = True
def check(msg, cond):
    global ok
    print(("ok   " if cond else "FAIL ") + msg, flush=True)
    if not cond: ok = False

for a in (Fraction(1), Fraction(2), Fraction(-3), Fraction(5, 7)):
    print("a =", a, flush=True)
    one = {(0, 0): Fraction(1)}
    H = {(1, 0): Fraction(1)}
    y = {(0, 1): Fraction(1)}
    m = {(0, -1): Fraction(1)}
    Z = mul(m, add(mul(H, H, a), one, -1), a)
    K0 = add(H, sc(a / 2, m))
    A = add(mul(Z, Z, a), sc(24, K0))
    B = add(add(mul(Z, A, a), sc(12, mul(H, Z, a))), sc(216, y))
    AB = add(mul(A, B, a), mul(B, A, a), -1)
    check("[A,B] = 5184 a", AB == {(0, 0): 5184 * a})
    J = add(add(mul(B, B, a), mul(A, mul(A, A, a), a), -1), sc(432, A))
    for nm, P, o, ty, cf in (("Z", Z, 2, -1, 1), ("A", A, 4, -2, 1), ("B", B, 6, -3, 1), ("J", J, 3, 0, 1728)):
        N, t = top(P)
        check("ord %s = %d, top term %s*y^%d" % (nm, o, cf, ty), N == o and t == {ty: Fraction(cf)})
    pw = {}
    def power(P, n):
        R = one
        for _ in range(n): R = mul(R, P, a)
        return R
    Ap = [power(A, i) for i in range(4)]
    Jp = [power(J, j) for j in range(4)]
    seen = set()
    good = True
    for i in range(4):
        for e in range(2):
            for j in range(4):
                P = mul(mul(Ap[i], B if e else one, a), Jp[j], a)
                N, t = top(P)
                want = {-2 * i - 3 * e: Fraction(1728) ** j}
                if N != 4 * i + 6 * e + 3 * j or t != want: good = False
                seen.add((N, -2 * i - 3 * e))
    check("A^i B^e J^j (i,j<=3, e<=1): order 4i+6e+3j, top term 1728^j y^(-2i-3e)", good)
    check("the 32 pairs (order, y-exponent) are pairwise distinct", len(seen) == 32)

# arithmetic of distinctness: (N, M) = (4i+6e+3j, 2i+3e) determines (i,e,j)
pairs = {}
for i in range(200):
    for e in range(2):
        for j in range(200):
            key = (4 * i + 6 * e + 3 * j, 2 * i + 3 * e)
            if key in pairs: ok = False
            pairs[key] = (i, e, j)
check("(4i+6e+3j, 2i+3e) injective on i,j<200, e in {0,1}", len(pairs) == 400 * 100 or len(pairs) == 200 * 2 * 200)
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
