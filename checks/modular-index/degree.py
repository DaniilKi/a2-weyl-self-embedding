"""degree.py -- Exact degree of the reduced fibre centre map Psi(Y,u) = (F,G) over F_p.

Input fibre_centre_p<p>.json:  sigma = S^p, tau = T^p in F_p[rho^{+-1}, Pi, Y^{+-1}].
Step 0  check the exponent pattern  sigma = rho^-2 F(Y, rho^3 Pi),  tau = rho^-1 G(Y, rho^3 Pi);  read F, G in F_p[Y^{+-1},u].
Step 1  Jacobian det d(F,G)/d(Y,u) is a nonzero Laurent polynomial (Psi dominant, generically etale, separable).
Step 2  F_p-point statistics of Psi on F_p^* x F_p (evidence only; target-count histogram by fibre size).
Step 3  [L(Y,u) : L(Y)] = 1, L = F_p(F,G): at a point (Y0,u0) where both leading u-coefficients are nonzero,
        gcd_X( F(Y0,X) - F(Y0,u0), G(Y0,X) - G(Y0,u0) ) = X - u0.  (gcd degree can only go up under specialisation.)
Step 4  minimal relation P(s,t,Y) = 0 with s=F, t=G: exact nullspace search over F_p, deg_Y <= 4, total (s,t)-degree <= m,
        increasing m; a relation of Y-degree 4 gives [L(Y):L] <= 4.  Also report that no relation of Y-degree <= 3 exists in the same box.
Step 5  irreducibility of P over F_p(s,t): a specialisation (s0,t0) in F_p^2 with nonzero leading coefficient where P(s0,t0,Y) is
        an irreducible quartic over F_p (a factorisation over F_p(s,t), after Gauss, would specialise).  Then
        [F_p(Y,u):F_p(F,G)] = [L(Y):L] = 4 exactly.
Usage: python degree.py p [mmax]
"""
import os; os.chdir(os.path.dirname(os.path.abspath(__file__))); OPSFILE = os.path.join('..', '..', 'support', '01', 'operators.json')
import json, sys, time, hashlib, random
import numpy as np
import sympy as sp

p = int(sys.argv[1]) if len(sys.argv) > 1 else 31
MMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 8
t0 = time.time()
src = json.load(open('fibre_centre_p%d.json' % p))
print("prime p =", p, "; field F_p; input sha256(data) =", src['sha256_of_data'], "; mmax =", MMAX)
ok = True

# ---- Step 0
def to_FG(terms, shift):
    d = {}
    for e, k, m, c in terms:
        if e != 3 * k + shift:
            return None
        d[(m, k)] = c % p        # (Y-exp, u-exp)
    return d

F = to_FG(src['data']['d2_image_S'], -2)
G = to_FG(src['data']['x2_image_T'], -1)
pattern = F is not None and G is not None
print("Step 0: exponent pattern sigma = rho^-2 F(Y, rho^3 Pi), tau = rho^-1 G(Y, rho^3 Pi):", pattern)
if not pattern:
    print("RESULT: FAIL pattern"); sys.exit(1)


# dense Laurent arrays: A[y - ymin, u]
class LP:
    def __init__(self, arr, ymin):
        self.a = arr % p; self.ymin = ymin

    @staticmethod
    def from_dict(d):
        ys = [m for m, _ in d]; us = [k for _, k in d]
        ymin = min(ys); a = np.zeros((max(ys) - ymin + 1, max(us) + 1), dtype=np.int64)
        for (m, k), c in d.items():
            a[m - ymin, k] = c
        return LP(a, ymin)

    def __mul__(self, o):
        a, b = self.a, o.a
        out = np.zeros((a.shape[0] + b.shape[0] - 1, a.shape[1] + b.shape[1] - 1), dtype=np.int64)
        for i, j in zip(*np.nonzero(b)):
            out[i:i + a.shape[0], j:j + a.shape[1]] = (out[i:i + a.shape[0], j:j + a.shape[1]] + a * b[i, j]) % p
        return LP(out, self.ymin + o.ymin)

    def todict(self):
        return {(int(i) + self.ymin, int(j)): int(self.a[i, j]) for i, j in zip(*np.nonzero(self.a))}


def ev(d, Y0, u0):
    return sum(c * pow(Y0, m % (p - 1), p) * pow(u0, k, p) for (m, k), c in d.items()) % p if u0 else \
        sum(c * pow(Y0, m % (p - 1), p) for (m, k), c in d.items() if k == 0) % p


def deriv(d, var):
    out = {}
    for (m, k), c in d.items():
        f = m if var == 'Y' else k
        if f % p:
            key = (m - 1, k) if var == 'Y' else (m, k - 1)
            out[key] = (out.get(key, 0) + c * f) % p
    return {k: v for k, v in out.items() if v}


# ---- Step 1
FY, Fu, GY, Gu = deriv(F, 'Y'), deriv(F, 'u'), deriv(G, 'Y'), deriv(G, 'u')
J = LP.from_dict(FY) * LP.from_dict(Gu)
J2 = LP.from_dict(Fu) * LP.from_dict(GY)
jd = J.todict()
for kk, v in J2.todict().items():
    jd[kk] = (jd.get(kk, 0) - v) % p
jd = {k: v for k, v in jd.items() if v}
print("Step 1: Jacobian det d(F,G)/d(Y,u) has %d nonzero terms; nonzero polynomial: %s; terms:" % (len(jd), bool(jd)),
      sorted(jd.items())[:6], "...")
ok &= bool(jd)

# ---- Step 2
img = {}
for Y0 in range(1, p):
    for u0 in range(p):
        img.setdefault((ev(F, Y0, u0), ev(G, Y0, u0)), []).append((Y0, u0))
hist = {}
for v in img.values():
    hist[len(v)] = hist.get(len(v), 0) + 1
print("Step 2: Psi on F_p^* x F_p (%d points): %d distinct targets; target-count histogram by F_p-fibre size:" % ((p - 1) * p, len(img)),
      sorted(hist.items()))
four = [k for k, v in img.items() if len(v) >= 4]
print("        targets with >= 4 F_p-preimages:", len(four), ("first: %s <- %s" % (four[0], img[four[0]])) if four else "")

# ---- Step 3
Xs = sp.symbols('X')
def upoly(d, Y0):
    co = {}
    for (m, k), c in d.items():
        co[k] = (co.get(k, 0) + c * pow(Y0, m % (p - 1), p)) % p
    return co

step3 = False
for Y0 in range(1, p):
    cF, cG = upoly(F, Y0), upoly(G, Y0)
    if not cF.get(4, 0) or not cG.get(6, 0):
        continue
    for u0 in range(p):
        f1 = sp.Poly(sum(c * Xs ** k for k, c in cF.items()) - ev(F, Y0, u0), Xs, modulus=p)
        f2 = sp.Poly(sum(c * Xs ** k for k, c in cG.items()) - ev(G, Y0, u0), Xs, modulus=p)
        g = sp.gcd(f1, f2)
        if g.degree() == 1:
            print("Step 3: at (Y0,u0) = (%d,%d), leading u-coefficients nonzero, gcd = %s -> [L(Y,u):L(Y)] = 1" % (Y0, u0, g.as_expr()))
            step3 = True
            break
    if step3:
        break
ok &= step3

# ---- Step 4
Fl, Gl = LP.from_dict(F), LP.from_dict(G)
Ylp = {i: LP.from_dict({(i, 0): 1}) for i in range(5)}
pw = {}
def power(a, b):
    if (a, b) not in pw:
        if a == 0 and b == 0:
            pw[(a, b)] = LP.from_dict({(0, 0): 1})
        elif a > 0:
            pw[(a, b)] = power(a - 1, b) * Fl
        else:
            pw[(a, b)] = power(a, b - 1) * Gl
    return pw[(a, b)]


def nullspace_mod_p(M):
    M = M.copy() % p
    nr, nc = M.shape
    piv = []; r = 0
    for c in range(nc):
        rows = np.nonzero(M[r:, c])[0]
        if len(rows) == 0:
            continue
        i = r + rows[0]
        M[[r, i]] = M[[i, r]]
        M[r] = M[r] * pow(int(M[r, c]), -1, p) % p
        nzr = np.nonzero(M[:, c])[0]
        for i2 in nzr:
            if i2 != r:
                M[i2] = (M[i2] - M[i2, c] * M[r]) % p
        piv.append(c); r += 1
        if r == nr:
            break
    free = [c for c in range(nc) if c not in piv]
    basis = []
    for fcol in free:
        v = np.zeros(nc, dtype=np.int64); v[fcol] = 1
        for k, c in enumerate(piv):
            v[c] = (-M[k, fcol]) % p
        basis.append(v)
    return basis


def relations(m, ydeg):
    cols = [(a, b, i) for i in range(ydeg + 1) for a in range(m + 1) for b in range(m + 1 - a)]
    dicts = [(power(a, b) * Ylp[i]).todict() for (a, b, i) in cols]
    keys = sorted(set(k for d in dicts for k in d))
    kidx = {k: n for n, k in enumerate(keys)}
    M = np.zeros((len(keys), len(cols)), dtype=np.int64)
    for j, d in enumerate(dicts):
        for k, v in d.items():
            M[kidx[k], j] = v
    return cols, nullspace_mod_p(M), M.shape


P = None
for m in range(1, MMAX + 1):
    cols, ns, shape = relations(m, 4)
    print("Step 4: box total (s,t)-degree <= %d, Y-degree <= 4: matrix %s, nullspace dimension %d  (%.1fs)" % (m, shape, len(ns), time.time() - t0), flush=True)
    if ns:
        cols3, ns3, shape3 = relations(m, 3)
        print("        same box with Y-degree <= 3: nullspace dimension %d" % len(ns3))
        v = ns[0]
        P = {c: int(v[j]) for j, c in enumerate(cols) if v[j]}
        break
if P is None:
    print("Step 4: no relation found up to m =", MMAX); print("RESULT: FAIL (no relation in box)"); sys.exit(2)
ydeg = max(i for (_, _, i) in P)
s, t, Ysym = sp.symbols('s t Y')
Pexpr = sum(c * s ** a * t ** b * Ysym ** i for (a, b, i), c in P.items())
print("        relation P(s,t,Y), Y-degree %d, %d terms:" % (ydeg, len(P)))
print("        P =", sp.Poly(Pexpr, Ysym, s, t, modulus=p).as_expr())
# re-verify the identity P(F,G,Y) = 0 with a second, plain-dict implementation (no numpy arrays)
def dmul(a, b):
    out = {}
    for (m1, k1), c1 in a.items():
        for (m2, k2), c2 in b.items():
            key = (m1 + m2, k1 + k2)
            out[key] = (out.get(key, 0) + c1 * c2) % p
    return {k: v for k, v in out.items() if v}
dpw = {(0, 0): {(0, 0): 1}}
def dpower(a, b):
    if (a, b) not in dpw:
        dpw[(a, b)] = dmul(dpower(a - 1, b), F) if a > 0 else dmul(dpower(a, b - 1), G)
    return dpw[(a, b)]
tot = {}
for (a, b, i), c in P.items():
    for (m, k), v in dpower(a, b).items():
        key = (m + i, k)
        tot[key] = (tot.get(key, 0) + c * v) % p
tot = {k: v for k, v in tot.items() if v}
ident = (tot == {})
print("        independent re-check P(F,G,Y) == 0 (plain dict arithmetic over F_p):", ident)
ok &= ident and ydeg == 4

# ---- Step 5
coeffY = sp.Poly(Pexpr, Ysym).all_coeffs()
lc = coeffY[0]
rng = random.Random(320)
irr = None
for trial in range(400):
    s0, t0_ = rng.randrange(p), rng.randrange(p)
    if int(sp.sympify(lc).subs({s: s0, t: t0_})) % p == 0:
        continue
    q = sp.Poly(Pexpr.subs({s: s0, t: t0_}), Ysym, modulus=p)
    if q.degree() == 4 and q.is_irreducible:
        irr = (s0, t0_, q.as_expr()); break
print("Step 5: specialisation with nonzero leading coefficient and irreducible quartic over F_p:", irr)
ok &= irr is not None

blob = json.dumps(sorted([[a, b, i, c] for (a, b, i), c in P.items()])).encode()
cert = {'script': 'degree.py', 'p': p,
        'meaning': 'P(s,t,Y)=sum c s^a t^b Y^i with P(F(Y,u),G(Y,u),Y)=0, F=rho^2 S^p, G=rho T^p in fibre coords; entries [a,b,i,c mod p]',
        'P': sorted([[a, b, i, c] for (a, b, i), c in P.items()]), 'irreducible_specialisation': [irr[0], irr[1]] if irr else None,
        'gcd_point_step3': step3, 'Fp_target_histogram': sorted(hist.items()), 'sha256_of_P': hashlib.sha256(blob).hexdigest()}
fn = 'degree_p%d.json' % p
json.dump(cert, open(fn, 'w'))
print("wrote", fn, "sha256(P) =", cert['sha256_of_P'], "time %.1fs" % (time.time() - t0))
print("RESULT: %s" % ("PASS degree of the fibre centre map mod %d is exactly 4 (relation of Y-degree 4, irreducible, u in L(Y))" % p if ok else "FAIL"))
sys.exit(0 if ok else 1)
