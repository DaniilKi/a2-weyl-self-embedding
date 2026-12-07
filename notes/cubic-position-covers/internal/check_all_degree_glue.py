"""Test exact regeneration and the modular degree bound in a twisted degree-six cylinder."""
from flint import nmod_poly
import sympy as sp


def check_prime(p):
    # Rows represent sums t^a f(theta), with theta=t*d/dt+i and i^2=-1.
    # Coefficients in this presentation belong to F_p. No evaluation on t^n
    # is used, since that representation would kill the central derivative.
    one=nmod_poly([1],p)
    theta=nmod_poly([0,1],p)
    def add(left,right,sign=1):
        out=left.copy()
        for shift,poly in right.items():
            coeff=out.get(shift,0)+sign*poly
            if coeff:
                out[shift]=coeff
            else:
                out.pop(shift,None)
        return out
    def multiply(left,right):
        out={}
        for a,f in left.items():
            for b,g in right.items():
                out[a+b]=out.get(a+b,0)+f.compose(theta+b)*g
        return {k:f for k,f in out.items() if f}
    def power(row,n):
        result={0:one}
        for _ in range(n):
            result=multiply(result,row)
        return result
    def bracket(left,right):
        return add(multiply(left,right),multiply(right,left),-1)

    d=6
    u={d:one}
    v={-d:theta*pow(d,-1,p)}
    P=add(u,power(v,4))
    Q=add(v,power(P,2))
    assert bracket(Q,P)=={0:one}
    recovered_v=add(Q,power(P,2),-1)
    assert recovered_v==v and add(P,power(recovered_v,4),-1)==u
    A,B=power(P,p),power(Q,p)
    U={d*p:one}
    W={-d*p:(theta**p-theta)*pow(d,-1,p)}
    assert power(v,p)==W
    assert A==add(U,power(W,4)) and B==add(W,power(A,2))
    assert add(A,power(add(B,power(A,2),-1),4),-1)==U
    n_degrees=tuple(max(f.degree() for f in row.values())//p for row in (A,B))
    assert n_degrees==(4,8)
    print(f"p={p}: unit bracket, two-way words, actual P^p and Q^p; centre N-degrees {n_degrees}.")


if __name__=="__main__":
    for prime in (11,19,23):
        check_prime(prime)
    T,N,g,X,Y=sp.symbols("T N g X Y")
    U=T**6
    W=(T**(-5)*N+g*T**(-6))/6
    A=U+W**4
    B=W+A**2
    F=X-(Y-X**2)**4
    assert sp.Poly(F,X,Y).total_degree()==8
    assert sp.simplify(F.subs({X:A,Y:B},simultaneous=True)-U)==0
    # The two polynomial shears have unit determinant. The input Jacobian
    # checks normalization even when the reduced scalar twist g is nonzero.
    assert sp.diff(U,T)*sp.diff(W,N)==1
    assert sp.diff(F,X)+2*X*sp.diff(F,Y)==1
    print("F has exact degree 8; F(A,B)=T^6; determinant 1; gradient has a unit combination.")
    # On the target Weyl field involute b -> b^-1, d/db -> -b^2 d/db.
    # The composed double-cover position and its normalized momentum are fixed.
    b=sp.symbols("b")
    position=b+1/b
    multiplier=1/sp.diff(position,b)
    assert sp.simplify(position.subs(b,1/b)-position)==0
    assert sp.simplify(multiplier.subs(b,1/b)*(-b**2)-multiplier)==0
    assert sp.factor(sp.diff(position.subs(b,T**6),T)*T**7)==6*(T**12-1).factor()
    print("One-way recovery control: fixed normalized pair, proper involution field, interior critical T^12=1.")
