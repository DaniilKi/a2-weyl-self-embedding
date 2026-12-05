"""Exact checks for the five-page paper. Run with Python 3, no dependencies."""
from collections import defaultdict
from fractions import Fraction as Q
from math import comb


class Operator(dict):
    """Left coefficients in the basis r^i y^j V^h, with V = -3r d/dy."""
    def __add__(self, other):
        result = self.copy()
        for key, value in other.items():
            result[key] = result.get(key, 0) + value
        return Operator((key, value) for key, value in result.items() if value)

    def __sub__(self, other):
        return self + (-1) * other

    def __rmul__(self, scalar):
        return Operator((k, scalar * v) for k, v in self.items() if scalar * v)

    def __mul__(self, other):
        result = defaultdict(int)
        for (i, j, h), u in self.items():
            for (l, m, t), v in other.items():
                factor = 1
                for s in range(h + 1):
                    if not factor:
                        break
                    result[i+l+s, j+m-s, h+t-s] += u*v*comb(h,s)*factor
                    factor *= -3 * (m-s)
        return Operator((k, v) for k, v in result.items() if v)

    def bracket(self, other):
        return self * other - other * self


def term(i=0, j=0, h=0):
    return Operator({(i, j, h): Q(1)})


one, y, V = term(), term(j=1), term(h=1)
b = one - Q(15,4)*term(j=2) + Q(9,8)*term(j=3) - Q(99,32)*term(j=2)*(y-2*one)*(y-2*one)
integral = Operator({(0,j+1,0): c/(j+1) for (_,j,_),c in b.items()})
K = b - Q(1,3)*term(2,0,1)
H = K - Q(1,2)*term(3,-1)
Z = term(0,-1)*(H*H-one)
A = Z*Z + 24*K
B = Z*A + 12*H*Z + 216*y
S = term(-2)*(A-24*one)
T = Q(1,5184)*term(-1)*B
f = 4*y + Q(5,2)*(3*one-y)*y*y
N = 9*y*b - 15*integral - Z - Q(1,3)*term(2)*f*V + Q(1,1296)*(60*one-A)*B + 4*term(3)
P = Q(1,5)*term(-4)*N


def polynomiality(U):
    """Return minimum i+j and each negative-r coefficient's first Taylor term."""
    groups = defaultdict(dict)
    for (i,j,h), c in U.items():
        groups[i,h][j] = c
    minimum = min(i+j for i,j,h in U)
    assert minimum >= 0
    jets = {}
    for (i,h), coefficients in sorted(groups.items()):
        if i >= 0:
            continue
        # All j are nonnegative here, by the first test.
        for n in range(max(coefficients)+1):
            value = sum(c*comb(j,n)*Q(2)**(j-n) for j,c in coefficients.items() if j >= n)
            if value:
                jets[i,h] = (n, value)
                break
        assert jets[i,h][0] >= -i
    return minimum, jets


def dr(U):
    # [d/dr,V]=V/r at fixed y.
    return Operator({(i-1,j,h):(i+h)*c for (i,j,h),c in U.items() if i+h})


def scaled_reversal(operator, shift):
    """Compute lambda^shift times reversal when the resulting phases are rational."""
    result = Operator()
    for (i, j, h), coefficient in operator.items():
        exponent = i + h + shift
        assert exponent % 3 == 0
        sign = (-1) ** ((h + exponent // 3) % 2)
        result += (sign * coefficient) * (term(h=h) * term(i,j))
    return result


if __name__ == "__main__":
    rows = [
        ('S', S, (4, 76, {(-2,0): (2,Q(3645,4))})),
        ('T', T, (6, 215, {(-1,0): (1,Q(-1,96))})),
        ('D-D0', P, (10, 822, {(-4,0): (4,Q(-44361,64)),
                                (-2,1): (2,-48), (-1,0): (1,Q(291,2))})),
    ]
    for name, operator, expected in rows:
        minimum, jets = polynomiality(operator)
        assert minimum == 0
        assert (max(h for i,j,h in operator), len(operator), jets) == expected
        print(name, 'descent row verified')
    # Reversal of D0 is -lambda^-1 (D0 + div D0), with div D0 = -9q/2.
    q = Q(1,3)*term(-1)*y*(2*one-y)
    assert scaled_reversal(A, 0) == A and scaled_reversal(B, 0) == B
    assert scaled_reversal(P, 1) + P == Q(-9,2)*q
    print('Sixth-root reversal verified for A, B and the transverse operator.')
    # D = d/dr + G; D0(y)=(9y-f)/(5r).
    G = P - Q(1,15)*term(-2)*(9*y-f)*V
    assert S.bracket(T) == one
    assert dr(S) + G.bracket(S) == {}
    assert dr(T) + G.bracket(T) == {}
    r = term(1)
    assert not S.bracket(r) and not T.bracket(r) and dr(r)+G.bracket(r) == one
    U = H*Z
    assert 216*y == B-Z*A-12*U
    assert 72*y*Z == A*A-Z*B-12*H*A-288*one
    assert H*U == Z+y*A-24*y*H-12*term(3)
    assert 72*y*H == 12*y*A-H*B+U*A+12*Z+72*term(3)
    print('All six Weyl relations and all four spanning identities hold.')
