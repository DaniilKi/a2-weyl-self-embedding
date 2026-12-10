"""fibre_centre.py -- Exact centre map of the rank-one fibre of the A_2 example modulo a prime p.

Input: fibre_form.json (S, T as sum_j c_j(r,y) d_y^j, exact over Q; from fibre_form.py).
For every r0 in F_p^* and pi0 in {0..NPI-1} we build the module M = F_p[Y^{+-1}][t]/(t^p - Y) of the fibre Weyl algebra
(y -> t, d_y -> d/dt + pi0; central y^p -> Y, d_y^p -> pi0^p = pi0), keep Y SYMBOLIC (Laurent polynomial arrays), and
apply the operator p times to e_0 = 1.  Centrality check: the result must be (Laurent polynomial in Y) * e_0.
The value is  op^p = f(rho, Y, Pi) at rho = r0 (r0^p = r0 in F_p), Pi = pi0.
Exponent bounds (from the fibre forms, as explained in NOTES): rho-exponents of S^p in [-2,10], of T^p in [-1,17];
Pi-degree <= order (4, 6).  Interpolation over F_p^* x {0..NPI-1} is overdetermined (consistency = check).
Output: fibre_centre_p<p>.json with sigma = S^p, tau = T^p as {[rho_exp, Pi_exp, Y_exp]: coeff mod p} and SHA-256.
Usage: python fibre_centre.py p [NPI]
"""
import os; os.chdir(os.path.dirname(os.path.abspath(__file__))); OPSFILE = os.path.join('..', '..', 'support', '01', 'operators.json')
import json, sys, time, hashlib
import numpy as np
from fractions import Fraction as Fr

p = int(sys.argv[1]) if len(sys.argv) > 1 else 31
NPI = int(sys.argv[2]) if len(sys.argv) > 2 else 9
t0 = time.time()
src = json.load(open('fibre_form.json'))
print("prime p =", p, "; field F_p; Y symbolic (Laurent), rho = r0 in F_p^* specialised, Pi = pi0 in 0..%d specialised" % (NPI - 1))
print("input fibre_form.json sha256(data) =", src['sha256_of_data'])
ORDER = {'x2_image_T': 6, 'd2_image_S': 4}
RHO_RANGE = {'x2_image_T': (-1, 17), 'd2_image_S': (-2, 10)}


def modp(v):
    v = Fr(v)
    assert v.denominator % p != 0, "denominator divisible by p"
    return v.numerator % p * pow(v.denominator % p, -1, p) % p


W = 2 * p + 7          # Y-exponent window
OFF = p + 3            # array column l <-> Y^(l-OFF)


def coeffs_at(key, r0):
    """list over j of dict m -> c_{j,m}(r0) mod p"""
    out = []
    for cj in src['data'][key]:
        d = {}
        for e, m, v in cj:
            d[m] = (d.get(m, 0) + modp(v) * pow(r0, e % (p - 1), p)) % p   # r0 in F_p^*: r0^e via e mod (p-1)
        out.append({m: c for m, c in d.items() if c})
    return out


def mul_y(V, m):
    """multiply by y^m (|m| < p) on M: t^i -> t^(i+m) with Y carry."""
    out = np.zeros_like(V)
    if m >= 0:
        # rows i < p-m: no wrap; rows i >= p-m: wrap to i+m-p with Y^+1
        out[m:, :] += V[:p - m, :]
        if m:
            out[:m, 1:] += V[p - m:, :-1]
            assert not V[p - m:, -1].any()
    else:
        k = -m
        out[:p - k, :] += V[k:, :]
        out[p - k:, :-1] += V[:k, 1:]
        assert not V[:k, 0].any()
    return out


def dmod(V, pi0):
    """(d/dt + pi0) on M."""
    out = (pi0 * V) % p
    idx = np.arange(1, p).reshape(-1, 1)
    out[:p - 1, :] = (out[:p - 1, :] + idx * V[1:, :]) % p
    return out


def apply(cs, V, pi0):
    Dj = [V]
    for _ in range(len(cs) - 1):
        Dj.append(dmod(Dj[-1], pi0))
    out = np.zeros_like(V)
    for j, cj in enumerate(cs):
        for m, c in cj.items():
            out = (out + c * mul_y(Dj[j], m)) % p
    return out


ok = True
results = {}
for key in ('d2_image_S', 'x2_image_T'):
    vals = {}
    for r0 in range(1, p):
        cs = coeffs_at(key, r0)
        for pi0 in range(NPI):
            V = np.zeros((p, W), dtype=np.int64); V[0, OFF] = 1
            for _ in range(p):
                V = apply(cs, V, pi0)
            central = not V[1:, :].any()
            ok &= central
            if not central:
                print("CENTRALITY FAIL", key, r0, pi0)
            vals[(r0, pi0)] = V[0, :].copy()
    print(key, "module runs done: %d, all central: %s, %.1fs" % (len(vals), ok, time.time() - t0), flush=True)
    # interpolation: unknowns (e,k) for each Y column
    e0, e1 = RHO_RANGE[key]; K = ORDER[key]
    cols = [(e, k) for e in range(e0, e1 + 1) for k in range(K + 1)]
    rows = sorted(vals)
    A = np.array([[pow(r0, e % (p - 1), p) * (pow(pi0, k, p) if k else 1) % p for (e, k) in cols] for (r0, pi0) in rows], dtype=np.int64)
    B = np.array([vals[rw] for rw in rows], dtype=np.int64)          # rows x W
    # solve A X = B mod p by Gaussian elimination on the augmented matrix
    M = np.concatenate([A, B], axis=1) % p
    nr, nc = A.shape
    piv_row = 0; pivots = []
    for c in range(nc):
        r = next((i for i in range(piv_row, nr) if M[i, c]), None)
        if r is None:
            continue
        M[[piv_row, r]] = M[[r, piv_row]]
        M[piv_row] = M[piv_row] * pow(int(M[piv_row, c]), -1, p) % p
        for i in range(nr):
            if i != piv_row and M[i, c]:
                M[i] = (M[i] - M[i, c] * M[piv_row]) % p
        pivots.append(c); piv_row += 1
    full_rank = len(pivots) == nc
    consistent = not M[piv_row:, nc:].any()
    print("  interpolation: unknowns per Y-power %d, equations %d, full column rank %s, overdetermined system consistent %s"
          % (nc, nr, full_rank, consistent))
    ok &= full_rank and consistent
    X = M[:nc, nc:]
    poly = {}
    for idx, (e, k) in enumerate(cols):
        for l in range(W):
            if X[idx, l]:
                poly[(e, k, l - OFF)] = int(X[idx, l])
    ys = [m for (_, _, m) in poly]; es = [e for (e, _, _) in poly]; ks = [k for (_, k, _) in poly]
    print("  %s^p: %d terms; rho-exp range %s, Pi-degree %d, Y-exp range %s" % (key, len(poly), (min(es), max(es)), max(ks), (min(ys), max(ys))))
    results[key] = poly

out = {k: sorted([[e, kk, m, c] for (e, kk, m), c in v.items()]) for k, v in results.items()}
blob = json.dumps(out, sort_keys=True).encode()
sha = hashlib.sha256(blob).hexdigest()
fn = 'fibre_centre_p%d.json' % p
json.dump({'script': 'fibre_centre.py', 'p': p, 'NPI': NPI,
           'meaning': 'sigma = S^p, tau = T^p in F_p[rho^{+-1}, Pi, Y^{+-1}]; entries [rho_exp, Pi_exp, Y_exp, coeff mod p]; rho = R^p = r^p, Y = y^p (y = 2-3xq), Pi = d_y^p (fibre coordinates r,y)',
           'sha256_of_data': sha, 'data': out}, open(fn, 'w'))
print("wrote", fn, "sha256(data) =", sha, "time %.1fs" % (time.time() - t0))
print("RESULT: %s" % ("PASS fibre centre map computed exactly mod %d (centrality + consistent interpolation)" % p if ok else "FAIL"))
sys.exit(0 if ok else 1)
