"""Own implementation of the second Weyl algebra A_2(Q) in normal form x^i q^j p^k z^l, p x = x p + 1, z q = q z + 1.
Elements: dict {(i,j,k,l): Fraction}.  Written for the hardening pass (independent of the Codex scripts)."""
from fractions import Fraction
from math import comb, factorial

def ff(n, t):
    r = 1
    for s in range(t): r *= (n - s)
    return r

_cache = {}
def _tab(k, a):
    key = (k, a)
    t = _cache.get(key)
    if t is None:
        t = [(s, comb(k, s) * ff(a, s)) for s in range(min(k, a) + 1)]
        _cache[key] = t
    return t

def add(u, v, c=1):
    w = dict(u)
    for k, x in v.items():
        y = w.get(k, 0) + c * x
        if y == 0: w.pop(k, None)
        else: w[k] = y
    return w

def scal(c, u):
    return {k: c * v for k, v in u.items()} if c != 0 else {}

def mul(u, v):
    w = {}
    for (i, j, k, l), c1 in u.items():
        for (a, b, c, d), c2 in v.items():
            cc = c1 * c2
            for s, f1 in _tab(k, a):
                for t, f2 in _tab(l, b):
                    key = (i + a - s, j + b - t, k - s + c, l - t + d)
                    y = w.get(key, 0) + cc * f1 * f2
                    if y == 0: w.pop(key, None)
                    else: w[key] = y
    return w

def const(c): return {(0, 0, 0, 0): Fraction(c)} if c != 0 else {}
X = {(1, 0, 0, 0): Fraction(1)}
Q = {(0, 1, 0, 0): Fraction(1)}
P = {(0, 0, 1, 0): Fraction(1)}
Z = {(0, 0, 0, 1): Fraction(1)}
ONE = const(1)
def sub(u, v): return add(u, v, -1)
def comm(u, v): return sub(mul(u, v), mul(v, u))
def power(u, n):
    r = ONE
    for _ in range(n): r = mul(r, u)
    return r
def poly(terms):
    """terms: iterable of (i,j,c) meaning c x^i q^j"""
    w = {}
    for i, j, c in terms:
        key = (i, j, 0, 0)
        w[key] = w.get(key, 0) + Fraction(c)
    return {k: v for k, v in w.items() if v != 0}
def equal(u, v): return sub(u, v) == {}
def order(u): return max((k[2] + k[3] for k in u), default=-1)

if __name__ == "__main__":
    assert comm(P, X) == ONE and comm(Z, Q) == ONE and comm(X, Q) == {} and comm(P, Q) == {} and comm(Z, X) == {} and comm(P, Z) == {}
    # associativity spot check
    f = add(mul(X, P), Q); g = add(mul(P, mul(P, X)), mul(Q, Z)); h = add(mul(Z, P), X)
    assert equal(mul(mul(f, g), h), mul(f, mul(g, h)))
    print("PASS weyl2 self-test")
