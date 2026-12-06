# Companion notes on the A₂ self-embedding

**Daniil Kiselev**

The [article (eight pages)](../papers/01-A2-self-embedding.pdf) and its [LaTeX source](01-A2-self-embedding.tex) give a hand proof of polynomiality by excluding three possible pole orders with one symmetry. These notes give a separate derivation by averaging a rational operator and record further consequences. The [exact checker](../support/01/check_operators.py) also verifies polynomiality directly.

**Summary.** We give four polynomial differential operators defining a proper self-embedding of $A_2(\mathbb C)$. The induced division ring extension has degree four on either side and has no proper intermediate division ring. The accompanying Lean project (complex coefficients only) verifies existence and nonsurjectivity, the extension to fractions, and the degree and primitivity of the commutative quartic. Since 5 December 2026 it also constructs the symbol and basis data of the Weyl division ring (`WeylSymbolData`) that the earlier audit took as a hypothesis, and proves that the division ring has dimension four over the image on both sides and that no unital subring lies strictly between the image and the division ring (`lean/index-four/PhysicalIndex.lean`; only the axioms `propext`, `Classical.choice`, `Quot.sound`). Rational coefficients and the iterates of index $4^n$ remain hand proofs. The trust boundary, the review status and what the embedding does not give for rank one are stated in sections 6 and 7 of the article (eight pages).

## The polynomial endomorphism

Work over $\mathbb Q$ in the algebra of polynomial differential operators in $x,q$. Write $y=2-3xq$, $r=xy$, $a=r^3$. Away from $r=0$, $(r,y)$ are rational coordinates. We construct two commuting Weyl pairs $(D,r)$ and $(S,T)$.

**The fibre pair.** For a polynomial $b$ to be chosen, put
$$H=a\partial_y+b(y)-a/(2y),\quad m=1/y,\quad K=H+am/2,\quad Z=m(H^2-1).$$
Only $[H,y]=a$ matters for now. Put $A=Z^2+24K$, $B=ZA+12HZ+216y$. Then
$$[A,B]=5184a. \tag{1}$$
Here is a short coefficient calculation. Write $\{U,V\}=UV+VU$, $d=[Z,-]$ and $C=3\{Z,K\}/4+a\,dm/8$. The basic brackets are $dK=a\{m,Z\}/2$, $dy=a\{m,K\}$, $[K,m]=-am^2$. In the bracket of $Z^2+tK$ with $Z^3+tC+3t^2y/8$, the linear term vanishes because
$$[Z^2,3\{Z,K\}/4]+[K,Z^3]=-d^2(dK)/4=-[Z^2,a\,dm/8].$$
The quadratic term vanishes because
$$[K,C]=-3a\{\{m,Z\},K\}/8+3a^2[m^2,Z]/16=-3[Z^2,y]/8;$$
the last equality uses $\{Z,\{m,K\}\}-\{\{m,Z\},K\}=[m,[K,Z]]$. The cubic term is $3at^3/8$. At $t=24$ the second entry is $B$ by $[Z,H]=amZ$. This proves (1). Thus $S=(A-24)/r^2$ and $T=B/(5184r)$ satisfy $[S,T]=1$.

**The transverse derivative.** Give $r,y,H$ weights $5,9,6$. With $J(y)=\int_0^y b$, the weights are realized by commutation with
$$E=5r\partial_r+9y\partial_y+(9yb-15J)/a.$$
Indeed $[E,H]=6H$ by differentiation. Put $\nabla=[E-Z/a,-]$. Since $[E,Z]=3Z+12m$ and $[Z,A]=12a\{m,Z\}$, we have $\nabla A=6A$. Also $\nabla H=6H-mZ$ and $\nabla y=9y-2mH$, giving
$$\nabla B-9B=12m(A-Z^2)+144Hm-432mH=0.$$
Consequently $\nabla S=-4S+144/r^2$, $\nabla T=4T$. By (1), the rational operator
$$D'=(5r)^{-1}(E-Z/a-4ST+144T/r^2)$$
satisfies $[D',r]=1$, $[D',S]=[D',T]=0$.

**Descent.** Choose $b$ with
$$b(0)=1,\quad b'(0)=0,\quad b(2)=-5,\quad b'(2)=-3/2,\quad J(2)=-34/5. \tag{2}$$
For instance $b=1-15y^2/4+9y^3/8-99y^2(y-2)^2/32$. The first four conditions fix its cubic part modulo $y^2(y-2)^2$, whose integral from zero to two is $16/15$.

Use the polynomial vector fields
$$V=3x^2\partial_x+(2-6xq)\partial_q=-3r\partial_y,\qquad
D_0=(1+3xq)\partial_x/2-3q^2\partial_q.$$
We have $D_0r=1$. Work in $\mathcal B=\mathbb Q[x,q][V]$ with coefficients on the left. Both component ideals $(x),(y)$ are preserved by $V$, and $r$ commutes with $\mathcal B$. At $y=0$, $H,K=1+O(y^2)$, hence $Z=O(y)$, $A-24=O(y^2)$ and $B=O(y)$. At $x=0$, $H,K=b+O(x^2)$ and $Z=z+O(x^2)$ for $z=(b^2-1)/y$. At $y=2$, $(b,z)=(-5,12)$ and $(b',z')=(-3/2,3/2)$. Thus $z^2+24b-24$ vanishes twice and $z(z^2+24b)+12bz+216y$ vanishes once. Since $y-2=-3xq$, $S,T$ are polynomial on both components.

Let $N=5r^4(D'-D_0)$. Writing $f=9y-5rD_0y=4y+5(3-y)y^2/2$ gives
$$N=-r^2 fV/3+9yb-15J-Z-4r^3ST+144rT.$$
In particular $N\in\mathcal B$. On $y=0$ it vanishes. On $x=0$ its value is $-90-15J(2)-12=0$ by (2).

We claim that locally at either component $N$ is scalar modulo $r^4$. Indeed $[N,U]=-5r^4[D_0,U]$ for $U=S,T$, and $[D_0,V]=9qV/2$. Reduction at the generic point gives ordinary differential operators over $\mathbb Q(q)$ or $\mathbb Q(x)$ with nonzero derivation. A Weyl pair in either ring has scalar joint centralizer. To see this, the leading coefficient $c$ of an order-$n$ operator commuting with an order-$m>0$ operator of leading coefficient $v$ satisfies $mv\,c'=nv'c$. Thus its centralizer has at most one independent leading coefficient per order. It cannot contain the quadratically many independent Weyl monomials $S^iT^j$ of $i+j\le k$, all of order $O(k)$. A nonconstant multiplication operator commutes only with multiplication operators. This proves the assertion about the joint centralizer, using simplicity of the first Weyl algebra for independence. Subtract the scalar residue of $N$, divide by the central uniformizer $r$, and repeat up to $r^4$.

Give $x,q,V$ degrees $1,-1,1$ modulo three. The formula for $N$ has degree zero. Hence its scalar expansion in $1,r,r^2,r^3$ contains only $1,r^3$ (scale by a cube root of unity after extending constants). Its constant term already vanishes on both components. Thus on each component $D'-D_0$ has at most a **scalar simple pole**.

Reverse products while sending $x,q$ to $-x,-q$ and fixing $\partial_x,\partial_q$. Denote this anti-involution by $*$. It preserves polynomial operators and each component. Crucially, $r^*=-r$, $A^*=A$ and $B^*=B$. For details, $V^*=V$ since $V$ has zero divergence, so $K^*=K$, $H^*=H+am=y^{-1}Hy$, and $Z^*=Z$. In $B^*-B$ the remaining terms are $[A,Z]+12([Z,H]+aZm)=0$. Hence $S^*=S$, $T^*=-T$. The average $D=(D'+D'^*)/2$ still satisfies all three transverse brackets, while the scalar simple pole changes sign. Thus $D$ is regular on both components. Here reversal preserves local regularity because it preserves each localized coefficient ring and $V$. The only original denominators were supported on $r=0$, so coefficientwise regularity on both components gives polynomiality globally.

For comparison with the coefficient tables in the Lean project, the average can be computed explicitly. Reversing the displayed $N$ gives $N^*-N=af'+4a$: the $4a$ comes from reversing $-4r^3ST$. Since $f'=4+15y(2-y)/2$, $y(2-y)=3rq$, and $D_0^*-D_0=-9q/2$, this gives $D'^*-D'=8/(5r)$. Thus averaging supplies precisely the $+4$ in $5rD$. In the original shifted vector field $\beta=V-9q^2$ the interpolation polynomial is $h=b-y^2(2-y)^2/3$, giving the quartic coefficient $-329/96$.

**Properness.** The Weyl relations give the unital endomorphism $(x,q,\partial_x,\partial_q)\mapsto(r,T,D,S)$, injective by simplicity. If it were surjective, it would identify $C(x)/(x)$ with $C(r)/(r)$, where $C$ denotes the centralizer. The former is the first Weyl algebra, a domain. In the latter the commuting classes of $x,y$ multiply to zero and neither vanishes: an equation $x=rW$ or $y=rW$ forces $W$ to have differential order zero, whereas $1/y,1/x$ are not polynomials. This proves properness. The same proof works after extension to $\mathbb C$.

## Generic fibre and a basis of four elements

Write $k=C(r)$ for $C=\mathbb Q$ or $\mathbb C$. Let $W$ be the division ring generated over $k$ by $A,B$, and let $D_{\mathrm{fib}}$ be the full fibre division ring generated by $H,y$. In the basis calculation below we abbreviate $D_{\mathrm{fib}}$ by $D$.

Give \(H,y\) weights \(2,3\), with \(k\) of weight zero. Since \([H,y]=a\), leading symbols commute and their products are multiplicative, also for fractions. Write \(\eta,\xi\) for their symbols. Then \(Z\) has symbol \(v=\eta^2/\xi\) of weight one, and the symbols of \(A,B\) are
\[
p=v^2+24\eta,\qquad b=v^3+36v\eta+216\eta^2/v .
\]
Here \(p,v\) are algebraically independent and \(8bv=-v^4+6pv^2+3p^2\). Over \(k(p)\) this is a rational function \(b\) of \(v\) of degree four: numerator and denominator are coprime. Consequently \(p,b\) are algebraically independent and \([k(p,v):k(p,b)]=4\).

The leading symbol of every element of \(W^\times\) belongs to \(k(p,b)\). Indeed, in a polynomial in ordered monomials \(A^iB^j\), the terms of greatest weight cannot cancel by algebraic independence of \(p,b\). Take quotients for the assertion about fractions. A right relation among \(1,Z,Z^2,Z^3\) over \(W\) would now give, at its maximal weight, a nonzero relation among \(1,v,v^2,v^3\) over \(k(p,b)\). Thus these four operators are right-linearly independent over \(W\); the same argument works on the left. This gives a quantum lower bound of four. 

**Theorem.** On the generic fibre the left and right degrees of \(D\) over \(W\) both equal four.

**Proof.** Retain the operator \(y\) to obtain the spanning identities. Put \(U=HZ\). Then
\[
216y=B-ZA-12U,\qquad 72yZ=A^2-ZB-12HA-288. \tag{3}
\]
For the first identity substitute \(K=H+am/2\) into \(B-ZA\) and use \([Z,H]=amZ\). For the second, multiply the first by \(Z\) on the left. Use \(Z^2=A-24H-12am,\ ZH=(H+am)Z,\ Zy=yZ+2amH\). The remaining product is \((H+am)(H+am/2)=H^2+3amH/2\), and \(H^2=1+yZ\).

Take the right \(W\)-span \(V\) of \(1,Z,H,U\). Equation (3) puts \(y,yZ\) in \(V\), hence \(H^2\in V\). Also
\[
HU=H^2Z=Z+yA-24yH-12a .
\]
Applying \(H\) on the left to the first identity in (3) and using this formula gives
\[
72yH=12yA-HB+UA+12Z+72a .
\]
Consequently \(yH,HU\in V\), so \(HV\subset V\). Now \(yU=H(yZ)-aZ\in V\), proving \(yV\subset V\). The elements of \(D\) preserving \(V\) by left multiplication form a division subring, since every nonzero such element acts injectively, hence bijectively, on the finite-dimensional right space \(V\). This subring contains \(k,H,y\), hence equals \(D\). Since \(1\in V\), we obtain \(D=V\). The four independent powers proved above give the reverse inequality.

For the left degree, reverse products, send \(r\) to \(-r\), and fix \(H,y\). This respects \([H,y]=a=r^3\). Follow this anti-automorphism by conjugation \(d\mapsto y^{-1}dy\). The composite fixes \(Z,K,m,y\) and negates \(a\), so it fixes \(A,B\) by their defining formulas (the commutator \([m,Z]\) changes sign). It carries a right basis to a left basis. \(\square\)

## A translated power basis in the full ring

For every $u\in F\setminus J$ there is an explicit $c\in J$ for which $1,u-c,(u-c)^2,(u-c)^3$ form both a left and a right basis over $J$. Use the right basis $1,Z,Z^2,Z^3$ established below and take $c$ to be the coefficient of $1$ in $u$. To see why this works, take the leading coefficient in transverse order and then its fibre weight symbol. This gives a multiplicative leading term in $k(p,v)$, lying in $k(p,w)$ for elements of $J$, with $w=(-v^4+6pv^2+3p^2)/(8v)$. Order the two degrees lexicographically. For $u-c$ the top terms add to a nonempty combination of $v,v^2,v^3$ over $k(p,w)$. Independence of $1,v,v^2,v^3$ prevents both cancellation and a value in the base field. The triple pole of the degree-four map rules out a quadratic intermediate field, so the leading term has degree four. Independence of its first four powers lifts on either side, as a relation would give one between terms of maximal degree. Every division ring containing $J$ and $u$ therefore contains a full basis of $F$.

**Consequences.** Let $\pi:F\to J$ take the constant coordinate in the displayed right basis. Then $F=J\oplus H$ as right $J$-spaces, with $H=ZJ+Z^2J+Z^3J$. Projection gives the same representative $u-\pi(u)$ throughout the additive coset $u+J$. Every nonzero $h\in H$ has the following property: each $f\in F$ has unique expressions $\sum_{i=0}^3 h^i a_i$ and $\sum_{i=0}^3 b_i h^i$ with $a_i,b_i\in J$. In particular $h^4$ has unique right and left quartic relations, and none of lower degree. The coefficients on the two sides can differ. The dimension three of $H$ is maximal for this property: a right subspace of dimension four is all of $F$ and contains $1$. The choice of $H$ uses the specified generator $Z$.

Any unital subring containing $J$ and $u\notin J$ already contains $h$ and all its right linear combinations of powers, hence is $F$. This last conclusion also follows from the old result: an intermediate subring is a finite-dimensional right $J$-space, and left multiplication by each nonzero element is injective and therefore surjective on it. The added information is the fixed three-dimensional family of bases and the explicit coordinate to subtract. Transport by $\Phi^n$ gives the same assertion between each pair of consecutive iterates; the inclusions across several steps have intermediate rings.

## The fibre extension has no intermediate division ring

Write \(R=r,\ L=D_{\mathrm{fib}},\ F=\operatorname{Frac}A_2(C)\), and \(J=\Phi(F)\) for the image under the endomorphism constructed above.

Use \(k=C(R)\), and write \(L\supset W\) for the generic fibre division rings in the degree-four proof.  In its weight filtration the ambient symbol field is \(k(p,v)\) and the image symbol field is \(k(p,b)\), where
\[
b=(-v^4+6pv^2+3p^2)/(8v).
\]
Here “symbol field” means the ordinary fraction field generated by all leading symbols. For the ambient ring, \(v=\eta^2/\xi\), \(\eta=(p-v^2)/24\) recover both ambient symbols. The weighted product law remains multiplicative for division fractions.

This commutative quartic extension is primitive. Over the algebraic closure of \(k(p)\), the rational function of \(v\) has degree four and a pole of order three at infinity. A tower of two quadratic extensions cannot have ramification index three: the two ramification indices multiply and each is at most two. Equivalently, already over \(k(p)\) the valuation at \(v=\infty\) restricts to three times the pole valuation at \(b=\infty\). Thus there is no quadratic intermediate field over the original constants.

Now take \(W\subseteq M\subseteq L\). If all leading symbols from \(M\) belong to \(k(p,b)\), then \(1,Z,Z^2,Z^3\) remain right-independent over \(M\): the terms of largest weight in a relation would contradict independence of \(1,v,v^2,v^3\). Since \([L:W]_r=4\), the tower law gives \(M=W\). Otherwise take \(u\in M\) with symbol outside \(k(p,b)\). Primitivity gives degree four for that symbol. The same largest-weight argument gives independence of \(1,u,u^2,u^3\) over \(W\), hence \(M=L\).

## Adding the transverse differentiation

In rational coordinates \(R,y=2-3xq\) one has \(x=R/y,\ q=(2-y)y/(3R)\). Thus the ambient Weyl division ring is generated by these coordinates and their two coordinate derivatives. The fibre ring \(L\) is generated by \(k,y,H\), with \(H=a\partial_y+h_0(R,y)\), \(a=R^3\), by the displayed formula for \(H\) and \([H,y]=a\). It contains all rational differential operators along \(y\). The displayed transverse operator \(D=D_0+L_0\) differs from \(\partial_R\) by a fibre operator: \(D_0\) is a vector field with \(D_0(R)=1\), and the correction \(L_0\) belongs to the fibre ring. Consequently \([D,L]\subset L\). Likewise \([D,W]\subset W\), since \(D\) commutes with \(S,T\) and differentiates \(C(R)\).

It follows that \(F=L(D;\operatorname{ad}D)\), \(J=W(D;\operatorname{ad}D)\), the differential Ore fraction rings in the same transverse variable. There is no polynomial relation in \(D\) over \(L\): commutation with \(R\) repeatedly extracts the highest coefficient times the factorial of the degree. Transverse order and leading coefficient thus exist for fractions, and leading coefficients multiply in their original order. In particular the leading coefficient of each nonzero element of \(J\) belongs to \(W\).

Let \(e_i=Z^i,\ 0\le i<4\). Their right independence over \(J\) follows by taking the leading transverse coefficient in a putative relation. Their right \(J\)-span contains \(L\) and is stable under left multiplication by \(L\). It is stable under \(D\) because \(De_i=e_iD+[D,e_i]\) with \([D,e_i]\in L\). Every nonzero left multiplier preserving the span acts bijectively by finite dimensionality over \(J\), so its inverse preserves the span. Since \(1\) belongs to it, the span is \(F\). Reversing sides gives the left basis by the same argument using the left fibre basis. Applying the embedding to each successive inclusion and multiplying dimensions gives left and right degree $4^n$ for the $n$th iterate.

For \(J\subseteq N\subseteq F\), take the residue division ring \(M\) of the transverse order on \(N\): use leading coefficients of order-zero elements together with zero. These form a division ring because leading coefficients add unless they cancel, and multiply and invert. Every leading coefficient in \(N\) occurs at order zero by multiplying on the right by a suitable power of \(D\). Hence \(W\subseteq M\subseteq L\). If \(M=W\), the four \(e_i\) remain independent over \(N\) by leading coefficients, forcing \(N=J\). If \(M=L\), lift the four \(e_i\) to order-zero elements of \(N\). Their independent leading coefficients make these lifts independent over \(J\), forcing \(N=F\). The fibre result exhausts both cases. In particular \(F=J(Z)\); also \(F=J(x)\), since \(x=R/y\notin W\) because the two component valuations agree on $W$ (ordered Weyl monomials stay independent after reduction), whereas $x$ has unequal valuations, and \(J\cap L=W\) by transverse leading coefficients.

## Related work

Bell, Ingalls and Ramkumar study embeddings of quotient division rings of differential operators on curves and ask about their degrees in §3, Question 2. Our operators are polynomial in two variables. [Bell, Ingalls and Ramkumar](https://arxiv.org/abs/1411.3574). A higher-rank construction appears in [Long, Appendix B](https://arxiv.org/abs/2608.23777). Historical priority and independent specialist assessment remain open.

