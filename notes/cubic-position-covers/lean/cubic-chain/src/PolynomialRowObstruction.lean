import RamifiedSubstitution

namespace BirationalBridge
open AlgebraicAnalysis OreAssociativity OreDivision Polynomial
noncomputable section
universe u
attribute [local instance] GoodPairPrime.field GoodPairPrime.algClosed GoodPairPrime.char
variable {R : Type u} [CommRing R] {m : AffineWordData} {c : Fin m.n → R} {N : ℕ} {s : R}

/-- A polynomial normal row after the rational differential substitution
is exactly an element of the regular polynomial differential algebra. -/
theorem polynomialOperator_iff {k : Type*} [Field k] (w : NormalOre (ratOre k)) :
    w∈(extendRegular (polyDeriv k) (ratOre k) (ratIncl k) (fun q => (ratOre_polynomial q).symm)).range ↔
    ∃ q : k[X][X], w=normalForm (ratOre k) (q.map (ratIncl k)) := by
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨q,rfl⟩ := normalForm_surjective _ v
    exact ⟨q,extendRegular_normal ..⟩
  · rintro ⟨q,rfl⟩
    exact ⟨normalForm _ q,extendRegular_normal ..⟩

/-- At a selected same-pair prime, only the two finite polynomial-row
certificates remain as inputs once H and its critical point are given. -/
theorem GoodPairPrime.no_polynomial_rows_at_critical (G : GoodPairPrime R m c N s)
    (H : G.k[X]) (hn : H.derivative≠0) (a : G.k) (critical : H.derivative.eval a=0)
    (twist : RatFunc G.k) :
    ¬ (∀ j, ∃ q : G.k[X][X],
      ramifiedSubstitution H hn twist (m.pair (fun l => G.point (c l)) j)=
        normalForm (ratOre G.k) (q.map (ratIncl G.k))) := by
  intro rows
  let k := G.k
  let i := ratIncl k
  let φ := ramifiedSubstitution H hn twist
  let compat := fun q : k[X] => (ratOre_polynomial q).symm
  have unit := G.pullback_jacobian_unit (polyDeriv k) (ratOre k) i compat
    (RatFunc.algebraMap_injective k) hn twist φ ((ramifiedSubstitution_d H hn twist).trans (momentum_normal_form H twist).symm)
    (fun x => (polynomialOperator_iff _).mpr ⟨C (C x),by rw [ramifiedSubstitution_c,Polynomial.map_C,normalForm_C]⟩)
    (fun j => (polynomialOperator_iff _).mpr (rows j))
  have ev := unit.map (evalRingHom a)
  change IsUnit (H.derivative.eval a) at ev
  simp [critical] at ev

/-- In odd characteristic the normalized physical double has reciprocal
Jacobian (2s)⁻¹ and every finite rational scalar twist is allowed. -/
theorem GoodPairPrime.no_polynomial_rows_at_double (G : GoodPairPrime R m c N s)
    (w : G.k) (two : (2:G.k)≠0) (twist : RatFunc G.k) :
    let H := C w+X^2
    ∃ hn : H.derivative≠0, ¬ (∀ j, ∃ q : G.k[X][X],
      ramifiedSubstitution H hn twist (m.pair (fun l => G.point (c l)) j)=
        normalForm (ratOre G.k) (q.map (ratIncl G.k))) := by
  intro H
  have d : H.derivative=C (2:G.k)*X := by simp [H,derivative_pow]
  have hn : H.derivative≠0 := d ▸ mul_ne_zero (C_ne_zero.mpr two) X_ne_zero
  exact ⟨hn,G.no_polynomial_rows_at_critical H hn 0 (by rw [d]; simp) twist⟩

end
end BirationalBridge

#print axioms BirationalBridge.polynomialOperator_iff
#print axioms BirationalBridge.GoodPairPrime.no_polynomial_rows_at_double
