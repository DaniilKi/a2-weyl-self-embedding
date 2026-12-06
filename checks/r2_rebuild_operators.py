"""Round 2 (a2-01-07), own exact rebuild of the operators of paper 01 from the paper's formulas.

Method (different from check_paper_vs_lean_tables.py, check_fibre_order.py, check_order_zero_action.py and from the
referee's ref_action.py): linear differential operators in x, q with coefficients in the FIELD Q(x,q), coefficients
on the left, represented as {(i,j): c} for c * d_x^i d_q^j, with sympy's fast fraction field QQ(x,q).  Nothing is
read from the Lean tables.  Everything is exact.

Built from the formulas of section 1-2 of the paper:
  y = 2-3xq, r = x y, V = 3x^2 d_x + (2-6xq) d_q, b = 1 - 15/4 y^2 + 9/8 y^3 - 99/32 y^2 (y-2)^2, I = int_0^y b,
  a = r^3, H = -r^2 V/3 + b - x r^2/2, K0 = H + a/(2y), Z = (1/y)(H^2-1),
  A = Z^2 + 24 K0, B = Z A + 12 H Z + 216 y, S = (A-24)/r^2, T = B/(5184 r),
  E = 5r d_r + 9y d_y + (9 y b - 15 I)/a   (d_r, d_y: partials at fixed y, resp. fixed r),
  Q = E - Z/a - 4 S T + 144 T/r^2 + 4,  D = Q/(5r).
Claims checked: (1) S, T, D have POLYNOMIAL coefficients (denominator constant in Q[x,q]);
(2) [S,T]=1, [D,r]=1, [D,S]=[D,T]=0, [r,S]=[r,T]=0 (the six Weyl brackets of Phi(x,q,d_x,d_q)=(r,T,D,S));
(3) [A,B]=5184 r^3; (4) the least common denominator of all coefficients of S, T, D has prime factors in {2,3,5}
(so Phi is defined over Z[1/30], used in Proposition 5); (5) the orders in (d_x,d_q) are printed.
Ends with PASS or FAIL.
"""
import sys, time
from math import comb
from fractions import Fraction
from sympy import QQ
from sympy.polys.fields import field

t0 = time.time()
K, x, q = field('x,q', QQ)
ONE = K.one
ZERO = K.zero

# ---- operators: dict {(i,j): coefficient in K} meaning c * dx^i dq^j (coefficient on the left) ----
def clean(P):
    return {k: v for k, v in P.items() if v != 0}

def add(P, Qq, c=1):
    R = dict(P)
    for k, v in Qq.items():
        R[k] = R.get(k, ZERO) + c * v
    return clean(R)

def smul(c, P):
    return clean({k: c * v for k, v in P.items()})

def dd(f, i, j):
    for _ in range(i): f = f.diff(x)
    for _ in range(j): f = f.diff(q)
    return f

def mul(P, Qq):
    """P*Q as operators: (c dx^a dq^b)(d dx^e dq^f) = sum_{s<=a, t<=b} C(a,s)C(b,t) c * (dx^s dq^t d) dx^{a-s+e} dq^{b-t+f}."""
    R = {}
    for (a, b), c in P.items():
        for (e, f), d in Qq.items():
            for s in range(a + 1):
                for t in range(b + 1):
                    der = dd(d, s, t) if (s or t) else d
                    if der == 0: continue
                    key = (a - s + e, b - t + f)
                    R[key] = R.get(key, ZERO) + comb(a, s) * comb(b, t) * c * der
    return clean(R)

def comm(P, Qq):
    return add(mul(P, Qq), mul(Qq, P), -1)

def func(f):      # multiplication operator
    return {(0, 0): K(f)} if f != 0 else {}

def lmul(f, P):   # f * P
    return clean({k: f * v for k, v in P.items()})

def is_poly(P):
    return all(v.denom.is_ground for v in P.values()) if P else True

def order(P):
    return max((i + j for (i, j) in P), default=-1)

def lcd(P):
    """lcm of denominators of the (polynomial) coefficients' rational coefficients."""
    from math import lcm
    L = 1
    for v in P.values():
        num = v.numer
        den = v.denom
        assert den.is_ground
        dc = QQ.to_sympy(den.LC) if hasattr(den, 'LC') else None
        # collect all rational coefficients
        for mon, co in num.terms():
            fr = Fraction(int(QQ.to_sympy(co).p), int(QQ.to_sympy(co).q)) / Fraction(int(QQ.to_sympy(dc).p), int(QQ.to_sympy(dc).q))
            L = lcm(L, fr.denominator)
    return L

def factor_small(n):
    f = {}
    for p in (2, 3, 5, 7, 11, 13):
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    return f, n

# ---- the objects of the paper ----
y = 2 - 3 * x * q
r = x * y
a = r ** 3
Rm = func(r)
V = {(1, 0): 3 * x ** 2, (0, 1): 2 - 6 * x * q}
Rat = lambda n, d: QQ(n) / QQ(d)
b = 1 - K(Rat(15, 4)) * y ** 2 + K(Rat(9, 8)) * y ** 3 - K(Rat(99, 32)) * y ** 2 * (y - 2) ** 2
# I(y) = integral_0^y b(s) ds, with y treated as a polynomial in x,q (formal antiderivative in the variable y)
from sympy import symbols, Rational, integrate, Poly
ys = symbols('ys')
bs = 1 - Rational(15, 4) * ys ** 2 + Rational(9, 8) * ys ** 3 - Rational(99, 32) * ys ** 2 * (ys - 2) ** 2
Is = integrate(bs, (ys, 0, ys))
# check the interpolation conditions of the paper
assert bs.subs(ys, 0) == 1 and bs.diff(ys).subs(ys, 0) == 0 and bs.subs(ys, 2) == -5 and bs.diff(ys).subs(ys, 2) == Rational(-3, 2)
assert Is.subs(ys, 2) == Rational(-34, 5)
def poly_in_y(expr):
    P = Poly(expr, ys)
    res = K.zero
    for (e,), co in P.terms():
        res += K(QQ.from_sympy(co)) * y ** e
    return res
Iy = poly_in_y(Is)
assert poly_in_y(bs) == b

H = add(add(lmul(-(r ** 2) / 3, V), func(b)), func(-x * r ** 2 / 2))
K0 = add(H, func(a / (2 * y)))
H2 = mul(H, H)
Z = lmul(1 / y, add(H2, func(ONE), -1))
A = add(mul(Z, Z), smul(24, K0))
B = add(add(mul(Z, A), smul(12, mul(H, Z))), func(216 * y))
S = lmul(1 / r ** 2, add(A, func(K(24)), -1))
T = lmul(1 / (5184 * r), B)
print("params: field Q(x,q); b, I as in the paper; objects built:", time.time() - t0, "s", flush=True)

ok = True
def check(name, cond):
    global ok
    print(("ok   " if cond else "FAIL ") + name, flush=True)
    if not cond: ok = False

check("H polynomial", is_poly(H))
check("K0 polynomial", is_poly(K0))
check("[H,y] = a (a=r^3), computed as operators", comm(H, func(y)) == func(a))
check("S polynomial", is_poly(S))
check("T polynomial", is_poly(T))
print("orders (d_x,d_q total): S", order(S), "T", order(T), "A", order(A), "B", order(B), flush=True)
check("[A,B] = 5184 r^3", comm(A, B) == func(5184 * a))
check("[S,T] = 1", comm(S, T) == func(ONE))
check("[r,S] = 0", comm(Rm, S) == {})
check("[r,T] = 0", comm(Rm, T) == {})

# E and D
# vector part of 5 r d_r + 9 y d_y in the coordinates (x,q): applied to x and q
Ex = -4 * x
Eq = -5 * q + 6 * (3 * x * q - 1) / x
s_scal = (9 * y * b - 15 * Iy) / a
E = add(add({(1, 0): Ex, (0, 1): Eq}, func(s_scal)), {})
Qop = add(add(add(E, lmul(-1 / a, Z)), smul(-4, mul(S, T))), add(lmul(144 / r ** 2, T), func(K(4))))
D = lmul(1 / (5 * r), Qop)
check("[Q-part] E commutes as stated: [E,H] = 6H (checks the integral term)", comm(E, H) == smul(6, H))
check("D polynomial", is_poly(D))
print("order of D", order(D), flush=True)
check("[D,r] = 1", comm(D, Rm) == func(ONE))
check("[D,S] = 0", comm(D, S) == {})
check("[D,T] = 0", comm(D, T) == {})

# denominators
from math import lcm
res = {}
for name, P in (("S", S), ("T", T), ("D", D), ("R", Rm)):
    if not is_poly(P):
        continue
    L = 1
    for v in P.values():
        num, den = v.numer, v.denom
        dcoef = den.LC
        for mon, co in num.terms():
            fr = Fraction(int(co.numerator), int(co.denominator)) / Fraction(int(dcoef.numerator), int(dcoef.denominator))
            L = lcm(L, fr.denominator)
    f, rest = factor_small(L)
    res[name] = (L, f, rest)
    print("lcd of coefficients of", name, "=", L, "= primes", f, "rest", rest, flush=True)
check("all denominators of S, T, D have only the prime factors 2,3,5 (Phi defined over Z[1/30])",
      all(res[n][2] == 1 and set(res[n][1]) <= {2, 3, 5} for n in ("S", "T", "D") if n in res))
print("time", round(time.time() - t0), "s")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
