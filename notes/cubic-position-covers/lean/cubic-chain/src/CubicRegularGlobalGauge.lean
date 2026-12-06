import CubicRegularMomentumGauge
import CubicGlobalIrregularCost

namespace CubicComponentBalance.Chart.SourceGerm
open PowerSeries CubicScaledOre CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def conjugate {D : Type*} [DivisionRing D] (v : D) (nz : v ≠ 0) : D →+* D where
  toFun a := v*a*v⁻¹
  map_one' := by rw [mul_one,mul_inv_cancel₀ nz]
  map_mul' a b := by simp only [mul_assoc,inv_mul_cancel_left₀ nz]
  map_zero' := by simp
  map_add' a b := by simp only [mul_add,add_mul]

private theorem conjugate_of_intertwines {D : Type*} [DivisionRing D] {v a b : D} (nz : v ≠ 0)
    (h : v*a=b*v) : conjugate v nz a=b := by
  change v*a*v⁻¹=b
  rw [h,mul_inv_cancel_right₀ nz]

/-- One conjugation simultaneously takes every regular member of the global
twisted target field into the untwisted local field and preserves all products. -/
theorem global_gauge_of_jacobian (c : SourceGerm K) (m e : ℕ) (he : e ≠ 0) (w : K) (root : w^e=1)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (du : c.onPositions m (sourceDerivation u) = c.jacobian m*((e : LocalDivision K m)*localCoordinate K m^(e-1)))
    (hu : c.onPositions m u ∈ targetScalars m e he)
    (R : PowerSeries K) (τ : Meromorphic K) (ht : τ ∈ expandedField K e he)
    (twist : c.onPositions m h = c.jacobian m * (seriesEmbedding m R +
      (e : LocalDivision K m)*localCoordinate K m^(e-1)*meromorphicLocal m τ)) :
    ∃ (g : PowerSeries K) (φ : LocalDivision K m →+* LocalDivision K m), constantCoeff g=1 ∧
      (∀ x, φ x = seriesEmbedding m g*x*(seriesEmbedding m g)⁻¹) ∧
      ∀ (P : longitudinal), embedChart P ∈ generatedOverParameter u (twistedMomentum u h) →
        φ (transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P)) ∈
          targetField m e w (0 : PowerSeries K) := by
  obtain ⟨g,unit,eqn⟩ := c.regular_gauge_of_jacobian m e he u h hn du R τ twist
  have gn : g ≠ 0 := by intro hz; simp [hz] at unit
  have nz := (map_ne_zero_iff _ (seriesEmbedding_injective m)).mpr gn
  let φ := conjugate (seriesEmbedding m g) nz
  refine ⟨g,φ,unit,fun _ => rfl,?_⟩
  have incl : targetScalars (K := K) m e he ≤ targetField m e w 0 := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨f,rfl⟩
    exact target_series_mem m e he w root 0 f
  have fixed (v : positionField) : φ (c.onPositions m v) = c.onPositions m v := by
    apply conjugate_of_intertwines
    have comm := (Commute.all (series K g) (meromorphicGerm c.onRegular c.onRegular_injective v)).map (meromorphicLocal m)
    rw [meromorphic_series,meromorphicGerm_at] at comm
    exact comm.eq
  have vm : φ (c.onOperators m (genericMomentum u h)) ∈ targetField m e w 0 := by
    rw [show φ _ = _ from conjugate_of_intertwines nz eqn]
    exact Subfield.add_mem _ (Subfield.subset_closure (Set.mem_insert _ _)) (incl (meromorphic_target_scalar m e he ht))
  intro P target
  obtain ⟨p,repr⟩ := c.realized_twisted_expression m P u h hn target
  rw [← c.local_momentum] at repr
  rw [repr,map_sum]
  apply Subfield.sum_mem
  intro i _
  rw [map_mul,map_pow,fixed]
  exact Subfield.mul_mem _ (incl (c.target_coefficients m e he u hu (p.coeff i))) (Subfield.pow_mem _ vm _)

theorem regular_global_gauge (c : SourceGerm K) (m e : ℕ) (he : e ≠ 0) (w : K) (root : w^e=1)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (mon : c.onPositions m u = localCoordinate K m^e)
    (hu : c.onPositions m u ∈ targetScalars m e he)
    (R : PowerSeries K) (τ : Meromorphic K) (ht : τ ∈ expandedField K e he)
    (twist : c.onPositions m h = c.jacobian m * (seriesEmbedding m R +
      (e : LocalDivision K m)*localCoordinate K m^(e-1)*meromorphicLocal m τ)) :
    ∃ (g : PowerSeries K) (φ : LocalDivision K m →+* LocalDivision K m), constantCoeff g=1 ∧
      (∀ x, φ x = seriesEmbedding m g*x*(seriesEmbedding m g)⁻¹) ∧
      ∀ (P : longitudinal), embedChart P ∈ generatedOverParameter u (twistedMomentum u h) →
        φ (transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P)) ∈
          targetField m e w (0 : PowerSeries K) := by
  exact c.global_gauge_of_jacobian m e he w root u h hn (c.derivative_monomial m e u mon) hu R τ ht twist

end
end CubicComponentBalance.Chart.SourceGerm
