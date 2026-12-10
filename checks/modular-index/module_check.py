"""module_check.py -- Direct check on simple A_2(F_p)-modules (no fibre model) of the reduction used in degree.py,
and an explicit 4-point fibre of the FULL centre map psi = (R^p, T^p, D^p, S^p) : F_p^4 -> F_p^4.

Module at (X0,Q0,Xi0,Th0) in F_p^4:  M = F_p[x,q]/(x^p - X0, q^p - Q0), x,q multiply, dx -> d/dx + lam, dq -> d/dq + mu with
lam = Xi0, mu = Th0 (lam^p = lam in F_p).  Each image operator is applied p times to a random vector v (operators rebuilt from
operators.json, normal-ordered terms x^a q^b dx^c dq^d); centrality = result is c*v; c is the central value.
Checks:
 (a) [S,T]v = v, [D,R]v = v at one point (relations rebuilt on the module);
 (b) at random points: R^p = X0*Y0 (Y0 = 2-3X0Q0); S^p = sigma(rho0,Y0,Pi_y), T^p = tau(rho0,Y0,Pi_y) from fibre_centre_p<p>.json,
     where (Pi_r, Pi_y) solve  Xi = (2-6XQ) Pi_r - 3Q Pi_y,  Theta = -3X^2 Pi_r - 3X Pi_y;
 (c) D^p - Pi_r does not change when Pi_r varies with (rho, Y, Pi_y) fixed (D = d_r + fibre operator);
 (d) a target of Psi(Y,u) with 4 F_p-preimages, lifted to 4 distinct points of F_p^4 (rho0 = 1, Pi_r adjusted so D^p agrees),
     all four having the same psi value computed directly.  By Zariski's main theorem (finite model over the normal base A^4),
     a fibre of a dominant map has at most [K:L]_sep points, so this is a model-free certificate [K:L] >= 4.
Usage: python module_check.py p [npts]
"""
import os; os.chdir(os.path.dirname(os.path.abspath(__file__))); OPSFILE = os.path.join('..', '..', 'support', '01', 'operators.json')
import json, sys, time, hashlib, random
import numpy as np
from fractions import Fraction as Fr

p = int(sys.argv[1]) if len(sys.argv) > 1 else 31
NPTS = int(sys.argv[2]) if len(sys.argv) > 2 else 6
t0 = time.time()
ops = json.load(open(OPSFILE))
fc = json.load(open('fibre_centre_p%d.json' % p))
print("prime p =", p, "; field F_p; operators.json sha256", hashlib.sha256(open(OPSFILE, 'rb').read()).hexdigest()[:16],
      "; fibre_centre sha256(data)", fc['sha256_of_data'][:16])
rng = random.Random(3201)


def modq(v):
    v = Fr(v)
    return v.numerator % p * pow(v.denominator % p, -1, p) % p


OPS = {k: [(a, b, c, d, modq(v)) for a, b, c, d, v in ops[k] if modq(v)] for k in ('x1_image_R', 'x2_image_T', 'd1_image_D', 'd2_image_S')}


def shiftmat(T0):
    Sm = np.zeros((p, p), dtype=np.int64)
    for i in range(p):
        if i + 1 < p:
            Sm[i + 1, i] = 1
        else:
            Sm[0, i] = T0
    return Sm


def mpowers(M, n):
    out = [np.eye(p, dtype=np.int64)]
    for _ in range(n):
        out.append(out[-1] @ M % p)
    return out


def prepare(X0, Q0, lam, mu):
    """per-point operator data: for each key, list of (c, d, Lx, Rq) with action V -> Lx @ (Dx^c Dq^d V) @ Rq^T."""
    Sx, Sq = shiftmat(X0), shiftmat(Q0)
    Px, Pq = mpowers(Sx, p - 1), mpowers(Sq, p - 1)
    Dm = np.zeros((p, p), dtype=np.int64)
    for i in range(1, p):
        Dm[i - 1, i] = i
    Dx = (Dm + lam * np.eye(p, dtype=np.int64)) % p
    Dq = (Dm + mu * np.eye(p, dtype=np.int64)) % p
    prep = {}
    for key, terms in OPS.items():
        groups = {}
        for a, b, c, d, v in terms:
            w = v * pow(X0, a // p, p) * pow(Q0, b // p, p) % p
            g = groups.setdefault((c, d, a % p), np.zeros((p, p), dtype=np.int64))
            g += w * Pq[b % p]
        lst = [(c, d, Px[ap], g % p) for (c, d, ap), g in groups.items()]
        prep[key] = lst
    return prep, Dx, Dq


def apply(key, V, prep, Dx, Dq):
    # V[i,j] = coefficient of x^i q^j; Dx acts on axis 0, Dq on axis 1 (V -> V @ Dq^T)
    cache = {}
    out = np.zeros_like(V)
    for c, d, Lx, Rq in prep[key]:
        if (c, d) not in cache:
            W = V
            for _ in range(c):
                W = Dx @ W % p
            for _ in range(d):
                W = W @ Dq.T % p
            cache[(c, d)] = W
        out = (out + Lx @ cache[(c, d)] @ Rq.T) % p
    return out


def central_value(key, prep, Dx, Dq, V0):
    V = V0
    for _ in range(p):
        V = apply(key, V, prep, Dx, Dq)
    k = np.argwhere(V0)[0]
    c = int(V[k[0], k[1]]) * pow(int(V0[k[0], k[1]]), -1, p) % p
    return c, bool(np.array_equal(V, c * V0 % p))


def psi(pt):
    prep, Dx, Dq = prepare(*pt)
    V0 = np.array([[rng.randrange(p) for _ in range(p)] for _ in range(p)], dtype=np.int64)
    vals, cen = [], True
    for key in ('x1_image_R', 'x2_image_T', 'd1_image_D', 'd2_image_S'):
        c, ok = central_value(key, prep, Dx, Dq, V0)
        vals.append(c); cen &= ok
    return tuple(vals), cen, (prep, Dx, Dq, V0)


def poly_eval(terms, rho, Pi, Y):
    return sum(c * pow(rho, e % (p - 1), p) * pow(Pi, k, p) * pow(Y, m % (p - 1), p) for e, k, m, c in terms) % p


def pis_from(X, Q, Xi, Th):
    a11, a12, a21, a22 = (2 - 6 * X * Q) % p, (-3 * Q) % p, (-3 * X * X) % p, (-3 * X) % p
    det = (a11 * a22 - a12 * a21) % p
    inv = pow(det, -1, p)
    Pr = (a22 * Xi - a12 * Th) * inv % p
    Py = (-a21 * Xi + a11 * Th) * inv % p
    return Pr, Py


def point_from(rho, Y, Pr, Py):
    X = rho * pow(Y, -1, p) % p
    Q = (2 - Y) * Y * pow(3 * rho, -1, p) % p
    Xi = ((2 - 6 * X * Q) * Pr - 3 * Q * Py) % p
    Th = (-3 * X * X * Pr - 3 * X * Py) % p
    return (X, Q, Xi, Th)


ok = True
# (a) relations at one point
pt = (5, 7, 11, 13)
prep, Dx, Dq = prepare(*pt)
V0 = np.array([[rng.randrange(p) for _ in range(p)] for _ in range(p)], dtype=np.int64)
A = lambda k, V: apply(k, V, prep, Dx, Dq)
r1 = np.array_equal((A('d2_image_S', A('x2_image_T', V0)) - A('x2_image_T', A('d2_image_S', V0))) % p, V0)
r2 = np.array_equal((A('d1_image_D', A('x1_image_R', V0)) - A('x1_image_R', A('d1_image_D', V0))) % p, V0)
r3 = not ((A('d1_image_D', A('x2_image_T', V0)) - A('x2_image_T', A('d1_image_D', V0))) % p).any()
print("(a) at", pt, ": [S,T]v = v:", r1, " [D,R]v = v:", r2, " [D,T]v = 0:", r3, "(%.1fs)" % (time.time() - t0), flush=True)
ok &= r1 and r2 and r3

# (b) random points
sig, tau = fc['data']['d2_image_S'], fc['data']['x2_image_T']
nb = 0
while nb < NPTS:
    X, Q, Xi, Th = (rng.randrange(p) for _ in range(4))
    Y = (2 - 3 * X * Q) % p
    if X == 0 or Y == 0:
        continue
    v, cen, _ = psi((X, Q, Xi, Th))
    rho = X * Y % p
    Pr, Py = pis_from(X, Q, Xi, Th)
    good = cen and v[0] == rho and v[3] == poly_eval(sig, rho, Py, Y) and v[1] == poly_eval(tau, rho, Py, Y)
    print("(b) point", (X, Q, Xi, Th), "psi =", v, "central:", cen, "R^p=XY, S^p=sigma, T^p=tau:", good, "(%.1fs)" % (time.time() - t0), flush=True)
    ok &= good; nb += 1

# (c) D^p - Pi_r along Pi_r-lines
for base in ((3, 4, 9), (17, 22, 5)):
    rho, Y, Py = base
    diffs = []
    for Pr in (0, 1, 19):
        v, cen, _ = psi(point_from(rho, Y, Pr, Py))
        ok &= cen
        diffs.append((v[2] - Pr) % p)
    good = len(set(diffs)) == 1
    print("(c) (rho,Y,Pi_y) =", base, ": D^p - Pi_r at Pi_r = 0,1,19:", diffs, "constant:", good, "(%.1fs)" % (time.time() - t0), flush=True)
    ok &= good

# (d) 4-point fibre of the full centre map
deg = json.load(open('degree_p%d.json' % p))
Fd = {(m, k): c for e, k, m, c in sig}   # at rho0 = 1: sigma = F(Y, Pi), tau = G(Y, Pi)
img = {}
for Y in range(1, p):
    for u in range(p):
        img.setdefault((poly_eval(sig, 1, u, Y), poly_eval(tau, 1, u, Y)), []).append((Y, u))
targets = sorted(k for k, v in img.items() if len(v) == 4)
tgt = targets[0]
pre = img[tgt]
print("(d) rho0 = 1, fibre-map target", tgt, "with F_p-preimages (Y, Pi_y):", pre)
pts = []
for Y, Py in pre:
    g, cen, _ = psi(point_from(1, Y, 0, Py))
    ok &= cen
    pts.append(point_from(1, Y, (-g[2]) % p, Py))      # choose Pi_r so that D^p = 0 (by (c), D^p = Pi_r + g)
vals = []
for P4 in pts:
    v, cen, _ = psi(P4)
    ok &= cen
    vals.append(v)
    print("    A_2 point (X,Q,Xi,Theta) =", P4, "-> psi =", v, "central:", cen, flush=True)
good = len(set(pts)) == 4 and len(set(vals)) == 1
print("(d) four distinct points of F_p^4 with identical psi (computed directly on A_2 modules):", good)
ok &= good
cert = {'script': 'module_check.py', 'p': p, 'fibre_points': pts, 'common_psi_value': list(vals[0]),
        'sha256': hashlib.sha256(json.dumps([pts, vals[0]]).encode()).hexdigest()}
json.dump(cert, open('fibre4_p%d.json' % p, 'w'))
print("wrote fibre4_p%d.json sha256 %s  time %.1fs" % (p, cert['sha256'], time.time() - t0))
print("RESULT: %s" % ("PASS direct A_2-module checks (relations, R^p, S^p, T^p vs fibre polynomials, D^p - Pi_r, 4-point fibre)" if ok else "FAIL"))
sys.exit(0 if ok else 1)
