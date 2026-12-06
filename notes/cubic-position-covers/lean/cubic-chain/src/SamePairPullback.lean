import SamePairCentreImage

namespace BirationalBridge
open AlgebraicAnalysis AlgebraicAnalysis.OreDivision AlgebraicAnalysis.OreAssociativity
noncomputable section
universe u
attribute [local instance] GoodPairPrime.field GoodPairPrime.algClosed GoodPairPrime.char
variable {R : Type u} [CommRing R] {m : AffineWordData} {c : Fin m.n → R} {N : ℕ} {s : R}

/-- After any ring pullback, a subring containing the two physical rows
and the scalars contains both ambient p-th powers. -/
theorem GoodPairPrime.ordinary_powers_mem (G : GoodPairPrime R m c N s)
    {E : Type*} [Ring E] (φ : IntegralWeyl G.k →+* E) (T : Subring E)
    (scalar : ∀ a, φ (scalarLetter G.k a) ∈ T)
    (row : ∀ j, φ (m.pair (fun l => G.point (c l)) j) ∈ T) (j : Fin 2) :
    φ (ordinaryLetters G.k j)^G.p ∈ T := by
  obtain ⟨F,values,_,_,surj⟩ := G.centre_automorphism
  let f : Plane G.k →ₐ[G.k] Plane G.k := MvPolynomial.aeval F
  have mem (q : Plane G.k) : φ (standardCentre G.k G.p (f q)) ∈ T := by
    induction q using MvPolynomial.induction_on with
    | C a => rw [show f (MvPolynomial.C a)=MvPolynomial.C a from f.commutes a,standardCentre_coeff]; exact scalar a
    | add a b ha hb => simpa only [map_add] using T.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul,map_mul,map_mul,show f (MvPolynomial.X i)=F i from MvPolynomial.aeval_X ..,values,map_pow]
      exact T.mul_mem ha (T.pow_mem (row i) _)
  obtain ⟨q,hq⟩ := surj (MvPolynomial.X j)
  change f q=MvPolynomial.X j at hq
  simpa only [hq,standardCentre_coord,map_pow] using mem q

/-- With the same-pair prime already fixed, it suffices to construct the
physical substitution on ordinary operators and show the two rows regular. -/
theorem GoodPairPrime.pullback_jacobian_unit (G : GoodPairPrime R m c N s)
    {B L : Type*} [CommRing B] [Field L]
    (δ : OreDivisionDerivation B) (Δ : OreDivisionDerivation L) (i : B →+* L)
    (compat : ∀ a, i (δ a)=Δ (i a)) (inj : Function.Injective i)
    {b : B} (bn : b≠0) (twist : L) (φ : IntegralWeyl G.k →+* NormalOre Δ)
    (momentum : φ (ordinaryLetters G.k 1)=normalForm Δ (Polynomial.monomial 1 (i b)⁻¹ + Polynomial.C twist))
    (scalar : ∀ a, φ (scalarLetter G.k a) ∈ (extendRegular δ Δ i compat).range)
    (rows : ∀ j, φ (m.pair (fun l => G.point (c l)) j) ∈ (extendRegular δ Δ i compat).range) :
    IsUnit b := by
  apply unit_jacobian_of_regular_power δ Δ i compat inj b bn twist G.p G.prime.pos
  rw [← momentum]
  exact G.ordinary_powers_mem φ _ scalar rows 1

end
end BirationalBridge

#print axioms BirationalBridge.GoodPairPrime.ordinary_powers_mem
#print axioms BirationalBridge.GoodPairPrime.pullback_jacobian_unit
