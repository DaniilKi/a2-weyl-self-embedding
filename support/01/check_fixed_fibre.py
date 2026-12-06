"""Exact check of the module identities behind 'the fixed fibre pair has no polynomial chart'.
Fibre ring L: elements sum_k c_k(y) H^k, c_k in Q(a)(y), with [H,y]=a (a a symbol).
Prints PASS or FAIL, exits non-zero on failure."""
import sys, sympy as sp
from sympy import binomial, factorial
a, y = sp.symbols('a y')
def clean(P): return {k: sp.cancel(sp.together(c)) for k, c in P.items() if sp.cancel(sp.together(c)) != 0}
def add(P, Q, s=1):
    R = dict(P)
    for k, c in Q.items(): R[k] = R.get(k, 0) + s*c
    return clean(R)
def scal(s, P): return clean({k: s*c for k, c in P.items()})
def mul(P, Q):
    R = {}
    for i, c in P.items():
        for j, d in Q.items():
            dj = d
            for l in range(0, i+1):
                if l > 0: dj = sp.diff(dj, y)
                if dj == 0: break
                R[i+j-l] = R.get(i+j-l, 0) + binomial(i, l)*a**l*c*dj
    return clean(R)
def mulop(P, Q): return mul(Q, P)
def pw(P, n, m=mul):
    R = {0: sp.Integer(1)}
    for _ in range(n): R = m(R, P)
    return R
def comm(P, Q, m=mul): return add(m(P, Q), m(Q, P), -1)
one = {0: sp.Integer(1)}; H = {1: sp.Integer(1)}; Y = {0: y}; M = {0: 1/y}
def build(m, sgn):
    # sgn = +1 for L_a, -1 for the reversed product (parameter -a); K0 = H + sgn*a*m/2
    Z = m(M, add(m(H, H), one, -1))
    K0 = add(H, scal(sgn*a/2, M))
    A = add(m(Z, Z), scal(24, K0))
    B = add(add(m(Z, A), scal(12, m(H, Z))), scal(216, Y))
    return Z, K0, A, B
Z, K0, A, B = build(mul, 1)
U = mul(H, Z)
ok = True
def req(name, lhs, rhs):
    global ok
    good = clean(add(lhs, rhs, -1)) == {}
    print(("ok   " if good else "FAIL ")+name); ok &= good
req("[H,y]=a", comm(H, Y), {0: a})
req("[A,B]=5184 a", comm(A, B), {0: 5184*a})
req("216y = B - ZA - 12U", scal(216, Y), add(add(B, mul(Z, A), -1), scal(12, U), -1))
req("72yZ = A^2 - ZB - 12HA - 288", scal(72, mul(Y, Z)), add(add(add(mul(A, A), mul(Z, B), -1), scal(12, mul(H, A)), -1), scal(288, one), -1))
req("HU = Z + yA - 24yH - 12a", mul(H, U), add(add(add(Z, mul(Y, A)), scal(24, mul(Y, H)), -1), scal(12*a, one), -1))
req("72yH = 12yA - HB + UA + 12Z + 72a", scal(72, mul(Y, H)), add(add(add(add(scal(12, mul(Y, A)), mul(H, B), -1), mul(U, A)), scal(12, Z)), scal(72*a, one)))
req("H^2 = 1 + yZ", mul(H, H), add(one, mul(Y, Z)))
req("yU = H(yZ) - aZ", mul(Y, U), add(mul(H, mul(Y, Z)), scal(a, Z), -1))
# B equals the cubic form used in the fixed-fibre file
K = K0
Bc = add(add(add(pw(Z, 3), scal(18, add(mul(Z, K), mul(K, Z)))), scal(-3*a, comm(M, Z))), scal(216, Y))
req("B = Z^3 + 18(ZK+KZ) - 3a[m,Z] + 216y", B, Bc)
# extraction: (ad y)^{4n} (A^n) = (4n)! a^{4n} y^{-2n}
for n in (1, 2):
    X = pw(A, n)
    for _ in range(4*n): X = comm(Y, X)
    req(f"(ad y)^{4*n}(A^{n}) = {4*n}! a^{4*n} y^(-{2*n})", X, {0: factorial(4*n)*a**(4*n)*y**(-2*n)})
# left module: reverse the product (parameter -a), conjugate by y: w -> y^{-1} w y
Zr, K0r, Ar, Br = build(mulop, -1)
conj = lambda w: mul(M, mul(w, Y))
req("left-module reversal: y^-1 A_{-a}(rev) y = A", conj(Ar), A)
req("left-module reversal: y^-1 B_{-a}(rev) y = B", conj(Br), B)
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
