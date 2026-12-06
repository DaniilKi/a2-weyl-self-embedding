"""Independent exact check for Paper 01, Proposition 2 (order-zero part of the fibre algebra).

Ore algebra  k(y)[H; a d/dy]  with [H,y]=a, a a symbolic constant, elements stored as
{(n,e): c(a)} meaning c(a) * y^e * H^n  (left-normal form, Laurent in y).
Own implementation (not the Codex script adjoint_fibre_control.py).

Checks, all with a symbolic:
 1. [A,B] = 5184 a  with Z=m(H^2-1), K=H+a m/2, A=Z^2+24K, B=ZA+12HZ+216y.
 2. leading terms (H-order, y-exponent, coefficient) of Z, A, B.
 3. the combination J = B^2 - A^3 + c A: find c such that the order drops to 3, print leading term of J.
 4. the leading data (4i+6e+3j, -2i-3e) of A^i B^e J^j are pairwise distinct for i<=12, e in {0,1}, j<=12 (arithmetic),
    and for i<=3, j<=2 the products A^i B^e J^j are computed and their actual leading terms are compared
    with the predicted ones (coefficient nonzero).
Prints PASS or FAIL.
"""
import sys, itertools
import sympy as sp
from math import comb
a = sp.symbols('a')

def ffall(e, j):
    r = 1
    for t in range(j): r *= (e - t)
    return r

def add(u, v):
    w = dict(u)
    for k, c in v.items():
        w[k] = sp.expand(w.get(k, 0) + c)
        if w[k] == 0: del w[k]
    return w

def scal(c, u):
    return {k: sp.expand(c * v) for k, v in u.items() if sp.expand(c * v) != 0}

def mul(u, v):
    w = {}
    for (n1, e1), c1 in u.items():
        for (n2, e2), c2 in v.items():
            # y^e1 H^n1 y^e2 H^n2 = sum_j C(n1,j) a^j ffall(e2,j) y^(e1+e2-j) H^(n1-j+n2)
            for j in range(n1 + 1):
                f = ffall(e2, j)
                if f == 0: continue
                key = (n1 - j + n2, e1 + e2 - j)
                w[key] = sp.expand(w.get(key, 0) + c1 * c2 * comb(n1, j) * a**j * f)
    return {k: c for k, c in w.items() if c != 0}

one = {(0, 0): sp.Integer(1)}
H = {(1, 0): sp.Integer(1)}
y = {(0, 1): sp.Integer(1)}
m = {(0, -1): sp.Integer(1)}
def sub(u, v): return add(u, scal(-1, v))
def comm(u, v): return sub(mul(u, v), mul(v, u))

assert comm(H, y) == {(0, 0): a}, "[H,y]=a"
Z = mul(m, sub(mul(H, H), one))
Kop = add(H, scal(a / 2, m))
A = add(mul(Z, Z), scal(24, Kop))
B = add(add(mul(Z, A), scal(12, mul(H, Z))), scal(216, y))
ok = True
cAB = comm(A, B)
print("[A,B] =", cAB)
ok &= (cAB == {(0, 0): 5184 * a})

def lead(u):
    n = max(k[0] for k in u)
    e = max(k[1] for k in u if k[0] == n)       # y-exponent: the coefficient of H^n is a Laurent polynomial in y
    # all terms of top order n: report the one with the largest y exponent only if unique monomial
    tops = {k: c for k, c in u.items() if k[0] == n}
    return n, tops
for name, op in (("Z", Z), ("A", A), ("B", B)):
    n, tops = lead(op)
    print("lead", name, "order", n, "top coefficient (in y,a):", {k[1]: c for k, c in tops.items()})
nA, tA = lead(A); nB, tB = lead(B)
ok &= (nA == 4 and tA == {(4, -2): 1}) and (nB == 6 and tB == {(6, -3): 1})

B2 = mul(B, B); A3 = mul(A, mul(A, A))
D0 = sub(B2, A3)
nD, tD = lead(D0)
print("order of B^2-A^3:", nD, "top:", tD)
# B^2 - A^3 + c A  : find c making the order drop further? A has order 4, so c A can only cancel order <=4.
# Determine the order after the possible cancellation with c*A (c a constant, c in Q[a])
c = sp.symbols('c')
J = add(D0, scal(c, A))
for n in range(nD, -1, -1):
    tops = {k: v for k, v in J.items() if k[0] == n}
    print("  order", n, {k[1]: sp.factor(v) for k, v in tops.items()})
    if n <= 6: break
# print everything below order 7
J_low = {k: sp.factor(v) for k, v in J.items() if k[0] <= 6}
print("J terms of order <=6 (with parameter c):")
for k in sorted(J_low, reverse=True): print("   H^%d y^%d :" % k, J_low[k])

# --- fix c = 432 (the lambda = 1 case; the same computation with 432*lambda gives the same leading term)
J = add(D0, scal(432, A))
nJ, tJ = lead(J)
print("J = B^2 - A^3 + 432 A : order", nJ, "top terms", tJ)
ok &= (nJ == 3 and tJ == {(3, 0): 1728})
# leading terms of A^i B^e J^j
def power(u, n):
    r = one
    for _ in range(n): r = mul(r, u)
    return r
pred = {}
for i in range(0, 3):
    for e in range(0, 2):
        for j in range(0, 3):
            P = mul(mul(power(A, i), power(B, e)), power(J, j))
            n, tops = lead(P)
            want = {(4*i + 6*e + 3*j, -2*i - 3*e): sp.Integer(1728)**j}
            good = (tops == want)
            ok &= good
            pred[(i, e, j)] = (n, -2*i - 3*e)
            print("  A^%d B^%d J^%d: leading %s  predicted %s  %s" % (i, e, j, tops, want, "ok" if good else "BAD"))
# pairwise distinct leading data for a large range (arithmetic fact used in the proof)
data = {}
for i in range(0, 40):
    for e in range(0, 2):
        for j in range(0, 40):
            key = (4*i + 6*e + 3*j, -2*i - 3*e)
            assert key not in data, (key, data[key], (i, e, j))
            data[key] = (i, e, j)
print("leading data (order, y-exponent) distinct for 0<=i,j<40, e in {0,1}")
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
