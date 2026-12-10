"""fibre_form.py -- Rewrite the images S = Phi(dq), T = Phi(q) of the A_2 example in fibre coordinates.

Coordinates (birational on the torus x != 0, y != 0):  r = x(2-3xq) = R,  y = 2-3xq;  inverse x = r/y, q = (2-y)y/(3r).
S and T commute with R (part of the six relations), hence after localisation they are r-linear differential operators in y:
    T = sum_j c_j(r,y) d_y^j ,  c_j in Q[r^{+-1}, y^{+-1}].
We compute c_j exactly over Q from the action on polynomials:  T(y^k) = sum_{j<=k} c_j k!/(k-j)! y^(k-j),  k = 0..ord,
where y^k = (2-3xq)^k is a polynomial in x,q and T acts by its normal-ordered monomials x^a q^b dx^c dq^d.
Checks (all exact over Q):
  (a) predicted action on y^k for k = ord+1, ord+2 and on r*y^k (r-linearity) agrees with the direct action;
  (b) [S,T] = 1 in the fibre Laurent Weyl algebra (Leibniz products in y, coefficients Laurent in r,y).
Input: ../../support/01/operators.json.  Output: fibre_form.json (+ SHA-256).
Prints RESULT: PASS / FAIL and exits non-zero on failure.
"""
import os; os.chdir(os.path.dirname(os.path.abspath(__file__))); OPSFILE = os.path.join('..', '..', 'support', '01', 'operators.json')
import json, sys, hashlib, time
from fractions import Fraction as Fr
from math import comb, factorial

t0 = time.time()
ops = json.load(open(OPSFILE))
print("field: Q (exact Fractions); input operators.json sha256", hashlib.sha256(open(OPSFILE, 'rb').read()).hexdigest())


def falling(n, k):
    out = 1
    for i in range(k):
        out *= (n - i)
    return out


def act(op, f):
    """op: list of [a,b,c,d,coef]; f: dict (i,j)->Fr polynomial in x,q.  Returns op(f)."""
    out = {}
    for a, b, c, d, v in op:
        v = Fr(v)
        for (i, j), w in f.items():
            if i < c or j < d:
                continue
            k = v * w * falling(i, c) * falling(j, d)
            key = (i - c + a, j - d + b)
            out[key] = out.get(key, 0) + k
    return {k: v for k, v in out.items() if v != 0}


def pmul(f, g):
    out = {}
    for (i, j), v in f.items():
        for (k, l), w in g.items():
            out[(i + k, j + l)] = out.get((i + k, j + l), 0) + v * w
    return {k: v for k, v in out.items() if v != 0}


Ypoly = {(0, 0): Fr(2), (1, 1): Fr(-3)}       # y = 2 - 3xq as polynomial in x,q
Rpoly = {(1, 0): Fr(2), (2, 1): Fr(-3)}       # r = 2x - 3x^2 q


def ypow(k):
    f = {(0, 0): Fr(1)}
    for _ in range(k):
        f = pmul(f, Ypoly)
    return f


# (2-y)^b expansions
def two_minus_y_pow(b):
    return {e: Fr(comb(b, e)) * (2 ** (b - e)) * (-1) ** e for e in range(b + 1)}


def to_ry(g):
    """polynomial in x,q -> Laurent dict (rexp, yexp) -> Fr via x = r/y, q = (2-y) y /(3r)."""
    out = {}
    for (a, b), v in g.items():
        base = v / Fr(3) ** b
        for e, w in two_minus_y_pow(b).items():
            key = (a - b, b - a + e)
            out[key] = out.get(key, 0) + base * w
    return {k: v for k, v in out.items() if v != 0}


def lmul(f, g):
    out = {}
    for (i, j), v in f.items():
        for (k, l), w in g.items():
            out[(i + k, j + l)] = out.get((i + k, j + l), 0) + v * w
    return {k: v for k, v in out.items() if v != 0}


def ladd(f, g, s=1):
    out = dict(f)
    for k, v in g.items():
        out[k] = out.get(k, 0) + s * v
    return {k: v for k, v in out.items() if v != 0}


def dy(f, n=1):
    """n-th y-derivative of a Laurent dict."""
    out = {}
    for (i, j), v in f.items():
        c = falling(j, n)
        if c:
            out[(i, j - n)] = out.get((i, j - n), 0) + v * c
    return {k: v for k, v in out.items() if v != 0}


def fibre_form(key, order):
    op = ops[key]
    cs = []
    for k in range(order + 1):
        g = to_ry(act(op, ypow(k)))
        # subtract sum_{j<k} c_j k!/(k-j)! y^(k-j)
        for j, cj in enumerate(cs):
            g = ladd(g, lmul(cj, {(0, k - j): Fr(falling(k, j))}), -1)
        cs.append({kk: v / factorial(k) for kk, v in g.items()})
    return cs


def apply_fibre(cs, f):
    """apply sum_j c_j d_y^j to a Laurent dict f in (r,y)."""
    out = {}
    for j, cj in enumerate(cs):
        out = ladd(out, lmul(cj, dy(f, j)))
    return out


def fib_mul(P, Qo):
    """product of fibre operators (lists of Laurent coefficients) in the y-Weyl algebra:
    (c d^j)(e d^l) = sum_i C(j,i) c e^{(i)} d^{j+l-i}."""
    out = [dict() for _ in range(len(P) + len(Qo) - 1)]
    for j, c in enumerate(P):
        if not c:
            continue
        for l, e in enumerate(Qo):
            if not e:
                continue
            for i in range(j + 1):
                ei = dy(e, i)
                if not ei:
                    continue
                term = lmul(c, ei)
                out[j + l - i] = ladd(out[j + l - i], {k: v * comb(j, i) for k, v in term.items()})
    return out


ok = True
forms = {}
for key, order in (('x2_image_T', 6), ('d2_image_S', 4)):
    cs = fibre_form(key, order)
    nterms = sum(len(c) for c in cs)
    rr = [e for c in cs for (e, _) in c]; yy = [e for c in cs for (_, e) in c]
    print(key, "fibre order", order, "terms", nterms, "r-exponent range", (min(rr), max(rr)), "y-exponent range", (min(yy), max(yy)),
          "leading coefficient", cs[-1])
    # check (a): y^k for k = order+1, order+2 and r*y^k
    for k in (order + 1, order + 2):
        direct = to_ry(act(ops[key], ypow(k)))
        pred = apply_fibre(cs, {(0, k): Fr(1)})
        good = (ladd(direct, pred, -1) == {})
        print("  check y^%d:" % k, good); ok &= good
    for k in (0, 3):
        direct = to_ry(act(ops[key], pmul(Rpoly, ypow(k))))
        pred = apply_fibre(cs, {(1, k): Fr(1)})
        good = (ladd(direct, pred, -1) == {})
        print("  check r*y^%d (r-linearity):" % k, good); ok &= good
    forms[key] = cs

S, T = forms['d2_image_S'], forms['x2_image_T']
ST, TS = fib_mul(S, T), fib_mul(T, S)
comm = [ladd(a, b, -1) for a, b in zip(ST, TS)]
nonzero = [(j, c) for j, c in enumerate(comm) if c]
good = (len(nonzero) == 1 and nonzero[0][0] == 0 and nonzero[0][1] == {(0, 0): Fr(1)})
print("[S,T] = 1 in the fibre Laurent Weyl algebra:", good, "" if good else nonzero[:2]); ok &= good

data = {k: [[[i, j, str(v)] for (i, j), v in sorted(c.items())] for c in cs] for k, cs in forms.items()}
blob = json.dumps(data, sort_keys=True).encode()
sha = hashlib.sha256(blob).hexdigest()
json.dump({'script': 'fibre_form.py', 'coordinates': 'r = x(2-3xq), y = 2-3xq; operator = sum_j c_j(r,y) d_y^j; entries [r_exp, y_exp, coeff]',
           'field': 'Q', 'sha256_of_data': sha, 'data': data}, open('fibre_form.json', 'w'))
print("wrote fibre_form.json sha256(data) =", sha, " time %.1fs" % (time.time() - t0))
print("RESULT: %s" % ("PASS fibre forms of S,T computed; action checks and [S,T]=1 hold over Q" if ok else "FAIL"))
sys.exit(0 if ok else 1)
