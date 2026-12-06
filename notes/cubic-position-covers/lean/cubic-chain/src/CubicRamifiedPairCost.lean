import CubicTranslatedJacobian
import CubicFixedRegularRows
import CubicRegularGlobalGauge
import CubicFixedRowCost

namespace CubicComponentBalance.Chart.SourceGerm
open CubicScaledOre CubicRamification PowerSeries AlgebraicAnalysis.OreAssociativity
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem position_at_point (c : SourceGerm K) (e : ℕ) (m : ℕ) (u : positionField)
    (mon : meromorphicGerm c.onRegular c.onRegular_injective u=uniformizer K^e) :
    c.onPositions m u = localCoordinate K m^e := by
  have H := congrArg (meromorphicLocal m) mon
  rw [meromorphicGerm_at,map_pow,uniformizer,meromorphic_series] at H
  exact H

private theorem monomial_scalar (c : SourceGerm K) (e m : ℕ) (he : e ≠ 0) (u : positionField)
    (mon : c.onPositions m u=localCoordinate K m^e) : c.onPositions m u ∈ targetScalars m e he := by
  rw [mon]
  have incl (f : PowerSeries K) : seriesEmbedding m (expand e he f) ∈ targetScalars m e he :=
    Subfield.subset_closure (Set.mem_range_self (f := (seriesEmbedding (K := K) m).comp
      ((expand e he : PowerSeries K →ₐ[K] PowerSeries K).toRingHom)) f)
  have H := incl X
  rw [expand_X,(seriesEmbedding m).map_pow] at H
  exact H

theorem regular_point_excludes_pair_of_jacobian (c : SourceGerm K) (e : ℕ) (he : e ≠ 0)
    (w : K) (hw : w ≠ 0) (move : w ≠ 1) (root : w^e=1) (u h : positionField) (hn : positionDerivative u ≠ 0)
    (du : c.onPositions 0 (sourceDerivation u) = c.jacobian 0*((e : LocalDivision K 0)*localCoordinate K 0^(e-1)))
    (hu : c.onPositions 0 u ∈ targetScalars 0 e he)
    (R : PowerSeries K) (τ : Meromorphic K) (ht : τ ∈ expandedField K e he)
    (twist : c.onPositions 0 h = c.jacobian 0 * (seriesEmbedding 0 R +
      (e : LocalDivision K 0)*localCoordinate K 0^(e-1)*meromorphicLocal 0 τ))
    (P Q : longitudinal) (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h)) :
    Q*P-P*Q ≠ 1 := by
  obtain ⟨g,φ,gu,form,mem⟩ := c.global_gauge_of_jacobian 0 e he w root u h hn du hu R τ ht twist
  let Φ := φ.comp ((transportRegular 0 c.S c.T c.ht c.st).comp (operatorGerm c.r c.a c.interior))
  have reg (A : longitudinal) : Φ A ∈ (regularRealization (K := K) 0).range := by
    change φ _ ∈ _
    rw [form]
    apply regular_gauge_member 0 g gu
    obtain ⟨a,j,rep⟩ := regular_at_ramification c.r c.a c.interior 0 c.S c.T c.ht c.st A
    rw [RingHom.comp_apply,rep,localOperator]
    apply Subring.sum_mem
    intro i _
    let S := (regularRealization (K := K) 0).range
    have cf : seriesEmbedding 0 (a i) ∈ S := ⟨normalCoefficient _ _,regularRealization_coeff 0 _⟩
    have dv : localDerivative K 0 ∈ S := ⟨normalVariable _,regularRealization_variable 0⟩
    exact S.mul_mem cf (S.pow_mem dv i)
  intro unit
  apply fixed_regular_no_pair w hw move (Φ P) (Φ Q) (reg P) (reg Q)
    (targetField_fixed 0 e w hw root 0 (mem P p)) (targetField_fixed 0 e w hw root 0 (mem Q q))
  apply sub_eq_iff_eq_add.mpr
  simpa only [Φ.map_add,Φ.map_mul,Φ.map_one] using congrArg Φ (sub_eq_iff_eq_add.mp unit)

theorem regular_point_excludes_pair (c : SourceGerm K) (e : ℕ) (he : e ≠ 0)
    (w : K) (hw : w ≠ 0) (move : w ≠ 1) (root : w^e=1) (u h : positionField) (hn : positionDerivative u ≠ 0)
    (mon : c.onPositions 0 u=localCoordinate K 0^e)
    (R : PowerSeries K) (τ : Meromorphic K) (ht : τ ∈ expandedField K e he)
    (twist : c.onPositions 0 h = c.jacobian 0 * (seriesEmbedding 0 R +
      (e : LocalDivision K 0)*localCoordinate K 0^(e-1)*meromorphicLocal 0 τ))
    (P Q : longitudinal) (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h)) :
    Q*P-P*Q ≠ 1 := by
  exact c.regular_point_excludes_pair_of_jacobian e he w hw move root u h hn (c.derivative_monomial 0 e u mon)
    (c.monomial_scalar e 0 he u mon) R τ ht twist P Q p q

/-- A global unit pair forces the pole case at each interior monomial
ramification point. A fixed target polynomial pays the appropriate cost there. -/
theorem translated_unit_pair_cost (c : SourceGerm K) (e : ℕ) (prime : Nat.Prime e)
    (w : K) (root : IsPrimitiveRoot w e) (u h : positionField) (hn : positionDerivative u ≠ 0)
    (b : K) (mon : meromorphicGerm c.onRegular c.onRegular_injective u=series K (C b+X^e))
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h))
    (L : longitudinal) (nz : L ≠ 0) (row : Polynomial (targetPositions u))
    (rep : embedChart L = ∑ i ∈ Finset.range (row.natDegree+1), (row.coeff i : Ambient)*(twistedMomentum u h)^i) :
    ∃ (m : ℕ) (f : PowerSeries K), m ≠ 0 ∧ ¬e ∣ m ∧
      c.onPositions m (Subfield.inclusion (targetPositions_le u.property) row.leadingCoeff) =
        seriesEmbedding m (expand e prime.ne_zero f) ∧
      (e=2 → row.natDegree ≤ f.order.toNat) ∧ (e=3 → 10*row.natDegree ≤ 9*f.order.toNat) := by
  obtain ⟨τ,ht,reg | irr⟩ := c.twist_dichotomy e prime.ne_zero h
  · obtain ⟨R,twist⟩ := reg
    have hw : w ≠ 0 := by intro hz; have eqn := root.pow_eq_one; rw [hz,zero_pow prime.ne_zero] at eqn; exact zero_ne_one eqn
    have move : w ≠ 1 := by
      intro hw1
      have H := root.dvd_of_pow_eq_one 1 (by rw [hw1,one_pow])
      exact prime.not_dvd_one H
    exact False.elim (c.regular_point_excludes_pair_of_jacobian e prime.ne_zero w hw move root.pow_eq_one u h hn
      (c.translated_jacobian 0 e u b mon) (c.translated_scalar 0 e prime.ne_zero u b mon) R τ ht (twist 0) P Q p q unit)
  · obtain ⟨m,B,hm,moving,pole,twist⟩ := irr
    have mom := c.pole_momentum_of_jacobian m e prime.ne_zero u h hn (c.translated_jacobian m e u b mon) B _ twist
    obtain ⟨_,f,lead,dbl,trp⟩ := c.fixed_row_pole_cost_of_scalar m e hm prime.ne_zero L nz u h row rep (c.translated_scalar m e prime.ne_zero u b mon) B pole _
      (meromorphic_target_scalar m e prime.ne_zero ht) mom w root prime moving
    exact ⟨m,f,hm,moving,lead,dbl,trp⟩

theorem ramified_unit_pair_cost (c : SourceGerm K) (e : ℕ) (prime : Nat.Prime e)
    (w : K) (root : IsPrimitiveRoot w e) (u h : positionField) (hn : positionDerivative u ≠ 0)
    (mon : meromorphicGerm c.onRegular c.onRegular_injective u=uniformizer K^e)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h))
    (L : longitudinal) (nz : L ≠ 0) (row : Polynomial (targetPositions u))
    (rep : embedChart L = ∑ i ∈ Finset.range (row.natDegree+1), (row.coeff i : Ambient)*(twistedMomentum u h)^i) :
    ∃ (m : ℕ) (f : PowerSeries K), m ≠ 0 ∧ ¬e ∣ m ∧
      c.onPositions m (Subfield.inclusion (targetPositions_le u.property) row.leadingCoeff) =
        seriesEmbedding m (expand e prime.ne_zero f) ∧
      (e=2 → row.natDegree ≤ f.order.toNat) ∧ (e=3 → 10*row.natDegree ≤ 9*f.order.toNat) := by
  apply c.translated_unit_pair_cost e prime w root u h hn 0 _ P Q unit p q L nz row rep
  simpa only [map_zero,zero_add,map_pow] using mon

end
end CubicComponentBalance.Chart.SourceGerm
