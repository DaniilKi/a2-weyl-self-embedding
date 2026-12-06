"""Second, structurally different check for Paper 01, Proposition 2 (order-zero part of the fibre algebra W).

Instead of the abstract Ore algebra of check_fibre_order.py, realise the fibre operators as honest differential
operators acting on y^n (n a symbolic integer exponent) with the EXPLICIT polynomial b of the paper,
b = 1 - 15 y^2/4 + 9 y^3/8 - 99 y^2 (y-2)^2/32, and a a symbol (a = r^3):

   H = a d/dy + b(y) - a/(2y),  K = H + a/(2y),  Z = (1/y)(H^2 - 1),  A = Z^2 + 24 K,
   B = Z A + 12 H Z + 216 y,    J = B^2 - A^3 + 432 A.

An operator X of order k acts as X(y^n) = y^n * P_X(n, y), with P_X a polynomial of degree k in n whose n^k coefficient is
(a/y)^k times the leading coefficient of X.  Checks (all exact):
  1. [A,B] = 5184 a (apply to y^n).
  2. degree in n and the n^k coefficient of A, B, J, and of the products A^i B^e J^j for i<=2, e<=1, j<=2:
     the leading coefficient is c * y^(-2i-3e) with c = 1728^j, order 4i+6e+3j.
  3. The map (i,e,j) -> (order, y-exponent) is injective on the (infinite) index set (arithmetic proof printed).
PASS / FAIL.
"""
import sys
import sympy as sp

n, y, a = sp.symbols('n y a')
b = 1 - sp.Rational(15, 4) * y**2 + sp.Rational(9, 8) * y**3 - sp.Rational(99, 32) * y**2 * (y - 2)**2


def mulf(f, P):          # (f(y) * X)(y^n) where X(y^n) = y^n P
    return sp.expand(f * P)


def H(P):                # H(y^n P) = y^n [ a (n P / y + P') + (b - a/(2y)) P ]
    return sp.expand(a * (n * P / y + sp.diff(P, y)) + (b - a / (2 * y)) * P)


def Kop(P):
    return sp.expand(H(P) + a / (2 * y) * P)


def Zop(P):
    return sp.expand((H(H(P)) - P) / y)


def Aop(P):
    return sp.expand(Zop(Zop(P)) + 24 * Kop(P))


def Bop(P):
    return sp.expand(Zop(Aop(P)) + 12 * H(Zop(P)) + 216 * y * P)


def Jop(P):
    return sp.expand(Bop(Bop(P)) - Aop(Aop(Aop(P))) + 432 * Aop(P))


one = sp.Integer(1)
ok = True

# shift: operators applied to y^n P(n,y) ; composition X Y applies Y first.
cAB = sp.expand(Aop(Bop(one)) - Bop(Aop(one)))
print("[A,B] on y^n:", sp.simplify(cAB))
ok &= sp.simplify(cAB - 5184 * a) == 0


def lead(P):
    P = sp.expand(P)
    pol = sp.Poly(P, n)
    k = pol.degree()
    return k, sp.simplify(pol.coeff_monomial(n**k))


def apply_word(i, e, j):
    P = one
    for _ in range(j):
        P = Jop(P)
    for _ in range(e):
        P = Bop(P)
    for _ in range(i):
        P = Aop(P)
    return P           # A^i B^e J^j (y^n) = y^n P


for name, op, kk, coef in (("A", Aop, 4, a**4 * y**-6), ("B", Bop, 6, a**6 * y**-9), ("J", Jop, 3, 1728 * a**3 * y**-3)):
    k, c = lead(op(one))
    print(name, "order", k, "leading coefficient", sp.factor(c))
    ok &= (k == kk and sp.simplify(c - coef) == 0)

for i in range(0, 3):
    for e in range(0, 2):
        for j in range(0, 3):
            P = apply_word(i, e, j)
            k, c = lead(P)
            want_k = 4 * i + 6 * e + 3 * j
            want_c = (a / y) ** want_k * sp.Integer(1728) ** j * y ** (-2 * i - 3 * e)
            good = (k == want_k and sp.simplify(c - want_c) == 0)
            ok &= good
            print("  A^%d B^%d J^%d: order %d, n^k coefficient / (a/y)^k = %s  %s" % (i, e, j, k, sp.factor(sp.simplify(c / (a / y) ** k)), "ok" if good else "BAD"))

# injectivity of (i,e,j) -> (4i+6e+3j, 2i+3e): given (N,M), 3j = N - 2M determines j, parity of M determines e, then i.
seen = {}
for i in range(0, 60):
    for e in range(0, 2):
        for j in range(0, 60):
            key = (4 * i + 6 * e + 3 * j, 2 * i + 3 * e)
            assert key not in seen, (key, seen[key], (i, e, j))
            seen[key] = (i, e, j)
print("injectivity checked for i,j < 60; proof: 3j = N-2M, e = M mod 2, i = (M-3e)/2")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
