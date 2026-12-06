import PolynomialRowObstruction

namespace BirationalBridge
open AlgebraicAnalysis OreAssociativity OreDivision Polynomial
noncomputable section
variable {k : Type*} [Field k]

/-- Equality with the rational quotient rule used in the physical model.
The computation here is valid in every characteristic. -/
theorem ratOre_quotient_rule (f : RatFunc k) :
    ratOre k f=(ratIncl k f.num.derivative-f*ratIncl k f.denom.derivative)/ratIncl k f.denom := by
  have nz : ratIncl k f.denom≠0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr f.denom_ne_zero
  have eq : f*ratIncl k f.denom=ratIncl k f.num := ((div_eq_iff nz).mp f.num_div_denom).symm
  have diff := congrArg (ratOre k) eq
  rw [(ratOre k).leibniz',ratOre_polynomial,ratOre_polynomial] at diff
  apply (eq_div_iff nz).mpr
  linear_combination diff

theorem doublePosition_formula (w : k) :
    ramifiedPosition (C w+X^2)=eval₂RingHom RatFunc.C (RatFunc.C w+RatFunc.X^2) := by
  apply Polynomial.ringHom_ext
  · intro s
    change ratIncl k ((C s).comp (C w+X^2))=_
    rw [C_comp,RatFunc.algebraMap_C]
    exact (eval₂_C ..).symm
  · change ratIncl k (X.comp (C w+X^2))=_
    rw [X_comp,map_add,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
    exact (eval₂_X ..).symm

/-- The physical finite Laurent twist may be given as g =
(2s)⁻¹ times its principal part. The actual PBW row formula is identical
after any specialization in which the double stays tame. -/
theorem ramifiedSubstitution_double_row (w : k) (hn : (C w+X^2).derivative≠0)
    (g : RatFunc k) (q : k[X][X]) :
    ramifiedSubstitution (C w+X^2) hn g (normalForm _ q)=q.eval₂
      ((normalCoefficient _).comp (eval₂RingHom RatFunc.C (RatFunc.C w+RatFunc.X^2)))
      (normalCoefficient _ (2*RatFunc.X)⁻¹ * normalVariable _ + normalCoefficient _ g) := by
  rw [ramifiedSubstitution_row,doublePosition_formula,ramifiedMomentum]
  have d : (C w+X^2).derivative=C (2:k)*X := by simp [derivative_pow]
  rw [d,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X,map_ofNat]

/-- No polynomial normal row represents even one positive momentum power
at a critical point, for any rational scalar twist. -/
theorem critical_power_not_polynomial (H : k[X]) (hn : H.derivative≠0) (a : k)
    (critical : H.derivative.eval a=0) (g : RatFunc k) (n : ℕ) (pos : 0<n) :
    ¬ ∃ q : k[X][X], ramifiedSubstitution H hn g ((ordinaryLetters k 1)^n)=
      normalForm (ratOre k) (q.map (ratIncl k)) := by
  intro cert
  have mem := (polynomialOperator_iff _).mpr cert
  rw [map_pow,ramifiedSubstitution_d,←momentum_normal_form] at mem
  have h := unit_jacobian_of_regular_power (polyDeriv k) (ratOre k) (ratIncl k)
    (fun q => (ratOre_polynomial q).symm) (RatFunc.algebraMap_injective k) H.derivative hn g n pos mem
  have bad := h.map (evalRingHom a)
  change IsUnit (H.derivative.eval a) at bad
  simp [critical] at bad

/-- Concrete odd-prime test with a fourth-order scalar pole at the double. -/
theorem char_three_double_control :
    let k := ZMod 3
    let H := (X : k[X])^2
    ∃ hn : H.derivative≠0, ¬ ∃ q : k[X][X],
      ramifiedSubstitution H hn ((RatFunc.X : RatFunc k)⁻¹^4) ((ordinaryLetters k 1)^3)=
        normalForm (ratOre k) (q.map (ratIncl k)) := by
  intro k H
  have d : H.derivative=C (2:k)*X := by simp [H,derivative_pow]
  have two : (2:k)≠0 := by decide
  exact ⟨d ▸ mul_ne_zero (C_ne_zero.mpr two) X_ne_zero,
    critical_power_not_polynomial H _ 0 (by rw [d]; simp) _ 3 (by decide)⟩

end
end BirationalBridge

#print axioms BirationalBridge.ratOre_quotient_rule
#print axioms BirationalBridge.ramifiedSubstitution_double_row
#print axioms BirationalBridge.char_three_double_control
