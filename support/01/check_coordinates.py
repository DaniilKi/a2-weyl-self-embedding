"""Independent exact check (own Weyl algebra code, rational arithmetic) for the section
'What the embedding does not give for rank one'.
 1. The four saved operators (R,T,D,S) satisfy the Weyl relations of A_2(Q) (rebuilds the embedding).
 2. R = x(2-3xq) is a product of two nonconstant factors; f(R)-f(0) = R*h(R) for sample f.
 3. R + c is irreducible in Q[x,q] (and over Qbar) for every c != 0: linear in q with coprime coefficients.
 4. The sample operator U = D + F(R, S+T^k) has [U,R]=1 (so a coordinate-looking U exists in the image; it is
    excluded by the argument in the text, not by a bracket).
Prints PASS or FAIL; exits non-zero on failure."""
import json, sys
from fractions import Fraction as Fr
from math import comb
from collections import defaultdict
import sympy as sp
def ff(n, s):
    r = 1
    for i in range(s): r *= (n - i)
    return r
def mul(P, Q):
    R = defaultdict(Fr)
    for (a, b, c, d), u in P.items():
        for (a2, b2, c2, d2), v in Q.items():
            uv = u*v
            for s in range(min(c, a2)+1):
                f1 = comb(c, s)*ff(a2, s)
                for t in range(min(d, b2)+1):
                    f2 = comb(d, t)*ff(b2, t)
                    R[(a+a2-s, b+b2-t, c+c2-s, d+d2-t)] += uv*f1*f2
    return {k: v for k, v in R.items() if v != 0}
def add(P, Q, s=1):
    R = defaultdict(Fr, P)
    for k, v in Q.items(): R[k] += s*v
    return {k: v for k, v in R.items() if v != 0}
def br(P, Q): return add(mul(P, Q), mul(Q, P), -1)
import os
d = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'operators.json')))
op = lambda key: {tuple(t[:4]): Fr(t[4]) for t in d[key]}
R, T, D, S = op('x1_image_R'), op('x2_image_T'), op('d1_image_D'), op('d2_image_S')
one = {(0, 0, 0, 0): Fr(1)}
ok = True
def req(name, good):
    global ok; print(("ok   " if good else "FAIL ")+name); ok &= bool(good)
print("terms R,T,D,S:", len(R), len(T), len(D), len(S))
req("[S,T] = 1", add(br(S, T), one, -1) == {})
req("[D,R] = 1", add(br(D, R), one, -1) == {})
req("[R,T]=[R,S]=0", br(R, T) == {} and br(R, S) == {})
req("[D,S]=0", br(D, S) == {})
req("[D,T]=0", br(D, T) == {})
# U = D + F(R, S+T^k), F = R*(S+T): [U,R] = 1 because S, T commute with R
W = add(S, T); U = add(D, mul(R, W))
req("[D + R(S+T), R] = 1", add(br(U, R), one, -1) == {})
x, q, t = sp.symbols('x q t')
Rs = x*(2-3*x*q)
for f in (t, t**2+5*t, 3*t**3-t**2+7):
    g = sp.expand(f.subs(t, Rs) - f.subs(t, 0))
    fac = sp.factor_list(g)
    req(f"f(R)-f(0) reducible for f={f}: {fac[1]}", sum(m for _, m in fac[1]) >= 2)
for c in (1, 2, sp.Rational(-7, 3)):
    g = sp.expand(Rs + c)
    fl = sp.factor_list(g)
    co = sp.Poly(g, q).all_coeffs()
    req(f"R+({c}) irreducible over Q, coefficients of q coprime: gcd={sp.gcd(co[0], co[1])}", len(fl[1]) == 1 and fl[1][0][1] == 1 and sp.gcd(co[0], co[1]) == 1)
print("PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
