import CubicGlobalTwistAlternative
import CubicRegularMomentumGauge

namespace CubicComponentBalance.Chart.SourceGerm
open CubicScaledOre CubicRamification PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The pole estimate holds for any prescribed global row. Its polynomial
and leading coefficient may therefore be fixed before choosing a point. -/
theorem fixed_row_pole_cost_of_scalar (c : SourceGerm K) (m e : ℕ) (hm : m ≠ 0) (he : e ≠ 0)
    (P : longitudinal) (hp : P ≠ 0) (u h : positionField)
    (p : Polynomial (targetPositions u))
    (row : embedChart P = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i)
    (hu : c.onPositions m u ∈ targetScalars m e he)
    (B : PowerSeries K) (pole : constantCoeff B ≠ 0) (τ : LocalDivision K m)
    (scalar : τ ∈ targetScalars m e he)
    (twist : c.onOperators m (genericMomentum u h) = targetDerivative m e B + τ)
    (w : K) (root : IsPrimitiveRoot w e) (prime : Nat.Prime e) (moving : ¬e ∣ m) :
    p ≠ 0 ∧ ∃ f : PowerSeries K,
      c.onPositions m (Subfield.inclusion (targetPositions_le u.property) p.leadingCoeff) =
        seriesEmbedding m (expand e he f) ∧
      (e=2 → p.natDegree ≤ f.order.toNat) ∧ (e=3 → 10*p.natDegree ≤ 9*f.order.toNat) := by
  let L := transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P)
  let F := (c.onPositions m).comp (Subfield.inclusion (targetPositions_le u.property))
  have repr := c.realize_prescribed_row m P u h p row
  rw [twist] at repr
  obtain ⟨member,unitW⟩ := translated_momentum m e he w root.pow_eq_one B τ scalar
  exact polynomial_shifted_cost m e hm he B pole w root prime moving _ member unitW L
    (c.transported_ne_zero m P hp) F (c.target_coefficients m e he u hu)
    (regular_at_ramification c.r c.a c.interior m c.S c.T c.ht c.st P) p repr

theorem fixed_row_pole_cost (c : SourceGerm K) (m e : ℕ) (hm : m ≠ 0) (he : e ≠ 0)
    (P : longitudinal) (hp : P ≠ 0) (u h : positionField)
    (p : Polynomial (targetPositions u))
    (row : embedChart P = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i)
    (mon : c.onPositions m u=localCoordinate K m^e)
    (B : PowerSeries K) (pole : constantCoeff B ≠ 0) (τ : LocalDivision K m)
    (scalar : τ ∈ targetScalars m e he)
    (twist : c.onOperators m (genericMomentum u h) = targetDerivative m e B + τ)
    (w : K) (root : IsPrimitiveRoot w e) (prime : Nat.Prime e) (moving : ¬e ∣ m) :
    p ≠ 0 ∧ ∃ f : PowerSeries K,
      c.onPositions m (Subfield.inclusion (targetPositions_le u.property) p.leadingCoeff) =
        seriesEmbedding m (expand e he f) ∧
      (e=2 → p.natDegree ≤ f.order.toNat) ∧ (e=3 → 10*p.natDegree ≤ 9*f.order.toNat) := by
  have hu : c.onPositions m u ∈ targetScalars m e he := by
    rw [mon]
    have incl (f : PowerSeries K) : seriesEmbedding m (expand e he f) ∈ targetScalars m e he :=
      Subfield.subset_closure (Set.mem_range_self (f := (seriesEmbedding (K := K) m).comp
        ((expand e he : PowerSeries K →ₐ[K] PowerSeries K).toRingHom)) f)
    have mem := incl X
    rw [expand_X,(seriesEmbedding m).map_pow] at mem
    exact mem
  exact c.fixed_row_pole_cost_of_scalar m e hm he P hp u h p row hu B pole τ scalar twist w root prime moving

end
end CubicComponentBalance.Chart.SourceGerm
