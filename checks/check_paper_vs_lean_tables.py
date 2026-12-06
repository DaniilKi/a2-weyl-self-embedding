"""Fidelity check (hardening pass, 6 Dec 2026): do the integer coefficient tables that the Lean theorem actually uses
(conjecture-E/agent3/lean/Witness.lean: opS, opT, opL, denS, denT, denL) agree with the formulas written in Paper 01?

Independent: own Weyl algebra code (weyl2.py), own parser, sympy only for the scalar polynomial identities.
Paper side (all in A_2(Q), no division needed):
  y=2-3xq, r=xy, V=3x^2 p+(2-6xq) z, b=1-15y^2/4+9y^3/8-99y^2(y-2)^2/32,  H=b-r^2 V/3 - x r^2/2  [= a d_y + b - a/(2y), a=r^3]
  L=(b-1)/y^2 - x^2 V/3 - x^3/2  with H-1=y^2 L;  Z=y L (H+1) [= y^-1 (H^2-1)];  K=H+x r^2/2 [= H+a/(2y)]
  A=Z^2+24K,  B=ZA+12HZ+216y.
Claims checked exactly:
  (1) H-1 = y^2 L, y Z = H^2-1, [H,y]=r^3.
  (2) R^2 * S = A-24  and  5184 * R * T = B,  with S=table_S/denS, T=table_T/denT, R = x y.
  (3) 5 R^4 D = EulerNum - Z - 4 R^3 S T + 144 R T + 4 R^3, D = table_D/denL,
      EulerNum = r^3 (-4 x p + 4 q z) - 3 r^2 y^2 z + 9 y b - 15 Jint(y),   Jint=int_0^y b.
  (4) the six Weyl brackets for the quadruple (R,T,D,S): [D,R]=1,[S,T]=1,[R,S]=[R,T]=[D,S]=[D,T]=0; and [A,B]=5184 r^3.
  (5) b(0)=1,b'(0)=0,b(2)=-5,b'(2)=-3/2,J(2)=-34/5, and the vector part of Euler equals 5 r d_r + 9 y d_y.
"""
import re, sys, time
from fractions import Fraction as Fr
import sympy as sp
from weyl2 import *

import os
# Witness.lean is the Lean file with the integer coefficient tables (repository: lean/Witness.lean).
# Usage: python check_paper_vs_lean_tables.py [path/to/Witness.lean]; default: look relative to this script.
_here = os.path.dirname(os.path.abspath(__file__))
_cands = ([sys.argv[1]] if len(sys.argv) > 1 else []) + [os.path.join(_here, p) for p in ("../lean/Witness.lean", "../../lean/Witness.lean", "Witness.lean")]
LEAN = next((c for c in _cands if os.path.exists(c)), None)
if LEAN is None:
    print("FAIL: Witness.lean not found; pass its path as the first argument"); sys.exit(2)
print("Witness.lean:", LEAN)
txt = open(LEAN, encoding="utf8").read()


def table(name):
    m = re.search(r"def %s : Terms := \[(.*?)\]" % name, txt, re.S)
    return [tuple(int(t) for t in tr) for tr in re.findall(r"\((\d+),(\d+),(-?\d+)\)", m.group(1))]


def oplist(name):
    m = re.search(r"def %s : List Terms := \[(.*?)\]" % name, txt, re.S)
    return [s.strip() for s in m.group(1).split(",")]


den = {n: int(re.search(r"def %s : Int := (\d+)" % n, txt).group(1)) for n in ("denS", "denT", "denL")}
print("denominators", den)
ops = {n: [table(c) for c in oplist(n)] for n in ("opS", "opT", "opL")}
print({n: [len(t) for t in v] for n, v in ops.items()})

ok = True


def check(name, cond):
    global ok
    print(("ok   " if cond else "FAIL ") + name, flush=True)
    ok &= bool(cond)


# ---- scalar identities with sympy
yy = sp.symbols("y")
bs = 1 - sp.Rational(15, 4) * yy**2 + sp.Rational(9, 8) * yy**3 - sp.Rational(99, 32) * yy**2 * (yy - 2)**2
Js = sp.integrate(bs, (yy, 0, yy))
check("b(0)=1, b'(0)=0, b(2)=-5, b'(2)=-3/2, J(2)=-34/5",
      bs.subs(yy, 0) == 1 and sp.diff(bs, yy).subs(yy, 0) == 0 and bs.subs(yy, 2) == -5 and
      sp.diff(bs, yy).subs(yy, 2) == sp.Rational(-3, 2) and Js.subs(yy, 2) == sp.Rational(-34, 5))
check("Lean's bW = paper's b", sp.expand(bs - (1 - sp.Rational(129, 8) * yy**2 + sp.Rational(27, 2) * yy**3 - sp.Rational(99, 32) * yy**4)) == 0)
check("Lean's integralW = int_0^y b", sp.expand(Js - (yy - sp.Rational(43, 8) * yy**3 + sp.Rational(27, 8) * yy**4 - sp.Rational(99, 160) * yy**5)) == 0)
rr = sp.symbols("r")
xs = rr / yy
qs = (2 - yy) * yy / (3 * rr)
vx = sp.simplify(5 * rr * sp.diff(xs, rr) + 9 * yy * sp.diff(xs, yy))
vq = sp.simplify(5 * rr * sp.diff(qs, rr) + 9 * yy * sp.diff(qs, yy))
check("5r d_r + 9y d_y = -4x d_x + (4q-3y^2/r) d_q", sp.simplify(vx + 4 * xs) == 0 and sp.simplify(vq - (4 * qs - 3 * yy**2 / rr)) == 0)

# ---- Weyl side
Y = sub(const(2), scal(3, mul(X, Q)))
R = mul(X, Y)
V = add(scal(3, mul(mul(X, X), P)), mul(sub(const(2), scal(6, mul(X, Q))), Z))


def polyY(coeffs):
    """sum coeffs[n] Y^n"""
    out = {}
    pw = ONE
    for n, c in enumerate(coeffs):
        out = add(out, scal(Fr(c), pw))
        pw = mul(pw, Y)
    return out


Y2 = mul(Y, Y)
bW = polyY([1, 0, Fr(-129, 8), Fr(27, 2), Fr(-99, 32)])
bpaper = add(ONE, add(scal(Fr(-15, 4), Y2), add(scal(Fr(9, 8), power(Y, 3)),
             scal(Fr(-99, 32), mul(Y2, mul(sub(Y, const(2)), sub(Y, const(2))))))))
check("b as element: expanded form = paper form", equal(bW, bpaper))
R2 = mul(R, R)
xr2 = mul(X, R2)
H = sub(sub(bW, scal(Fr(1, 3), mul(R2, V))), scal(Fr(1, 2), xr2))
Lw = sub(sub(polyY([Fr(-129, 8), Fr(27, 2), Fr(-99, 32)]), scal(Fr(1, 3), mul(mul(X, X), V))), scal(Fr(1, 2), power(X, 3)))
check("(1a) H - 1 = y^2 L", equal(sub(H, ONE), mul(Y2, Lw)))
Zop = mul(mul(Y, Lw), add(H, ONE))
check("(1b) y Z = H^2 - 1", equal(mul(Y, Zop), sub(mul(H, H), ONE)))
R3 = power(R, 3)
check("(1c) [H,y] = r^3", equal(comm(H, Y), R3))
beta = add(sub(scal(3, mul(mul(X, X), P)), scal(2, mul(sub(ONE, Y), Z))), scal(-9, mul(Q, Q)))
Jw = sub(sub(add(add(const(Fr(-419, 24)), scal(Fr(89, 6), Y)), scal(Fr(-329, 96), Y2)), scal(Fr(1, 2), power(X, 3))),
         scal(Fr(1, 3), mul(mul(X, X), beta)))
check("Lean's Jw = paper's L (beta = V - 9q^2)", equal(Jw, Lw))
Kop = add(H, scal(Fr(1, 2), xr2))
A = add(mul(Zop, Zop), scal(24, Kop))
B = add(add(mul(Zop, A), scal(12, mul(H, Zop))), scal(216, Y))
print("sizes: H", len(H), "Z", len(Zop), "A", len(A), "B", len(B), flush=True)


def operator_element(cs):
    """sum_k c_k beta^k  (left coefficients c_k(x,q); beta^k built by repeated left multiplication)"""
    out = {}
    w = ONE
    for c in cs:
        out = add(out, mul(poly(c), w))
        w = mul(beta, w)
    return out


t0 = time.time()
S_tab = operator_element(ops["opS"])
print("S table element: %d terms, %.1fs" % (len(S_tab), time.time() - t0), flush=True)
T_tab = operator_element(ops["opT"])
print("T table element: %d terms, %.1fs" % (len(T_tab), time.time() - t0), flush=True)
L_tab = operator_element(ops["opL"])
print("D table (beta part): %d terms, %.1fs" % (len(L_tab), time.time() - t0), flush=True)
twiceD0 = add(mul(add(ONE, scal(3, mul(X, Q))), P), scal(-6, mul(mul(Q, Q), Z)))
D_tab = add(L_tab, scal(Fr(den["denL"] // 2), twiceD0))
S_op = scal(Fr(1, den["denS"]), S_tab)
T_op = scal(Fr(1, den["denT"]), T_tab)
D_op = scal(Fr(1, den["denL"]), D_tab)
print("orders S,T,D:", order(S_op), order(T_op), order(D_op), flush=True)

check("(2a) R^2 S = A - 24", equal(mul(R2, S_op), sub(A, const(24))))
check("(2b) 5184 R T = B", equal(scal(5184, mul(R, T_op)), B))
Eul = add(sub(mul(R3, add(scal(-4, mul(X, P)), scal(4, mul(Q, Z)))), scal(3, mul(mul(R2, Y2), Z))),
          sub(scal(9, mul(Y, bW)), scal(15, polyY([0, 1, 0, Fr(-43, 8), Fr(27, 8), Fr(-99, 160)]))))
rhs = add(sub(sub(Eul, Zop), scal(4, mul(R3, mul(S_op, T_op)))), add(scal(144, mul(R, T_op)), scal(4, R3)))
check("(3) 5 R^4 D = Euler - Z - 4 R^3 S T + 144 R T + 4 R^3", equal(scal(5, mul(power(R, 4), D_op)), rhs))
check("(4a) [D,R] = 1", equal(comm(D_op, R), ONE))
check("(4b) [S,T] = 1", equal(comm(S_op, T_op), ONE))
check("(4c) [R,S] = 0 and [R,T] = 0", comm(R, S_op) == {} and comm(R, T_op) == {})
check("(4d) [D,S] = 0 and [D,T] = 0", comm(D_op, S_op) == {} and comm(D_op, T_op) == {})
check("(4e) [A,B] = 5184 r^3", equal(comm(A, B), scal(5184, R3)))
print("PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
