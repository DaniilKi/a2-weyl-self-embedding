import CubicReciprocalRow
import CubicRamifiedPairCost

namespace CubicComponentBalance.Chart.SourceGerm
open CubicScaledOre CubicRamification PowerSeries
attribute [-instance] positionFieldComm
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The same fixed global row pays the ramification cost at infinity after
multiplying its leading coefficient by (-1/u²)^j in the reciprocal parameter. -/
theorem reciprocal_unit_pair_cost (c : SourceGerm K) (e : ℕ) (prime : Nat.Prime e)
    (w : K) (root : IsPrimitiveRoot w e) (u h : positionField) (nu : u.val ≠ 0) (hn : positionDerivative u ≠ 0)
    (mon : (meromorphicGerm c.onRegular c.onRegular_injective u)⁻¹=uniformizer K^e)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h))
    (L : longitudinal) (nz : L ≠ 0) (row : Polynomial (targetPositions u))
    (rep : embedChart L = ∑ i ∈ Finset.range (row.natDegree+1), (row.coeff i : Ambient)*(twistedMomentum u h)^i)
    (target : embedChart L ∈ generatedOverParameter u (twistedMomentum u h)) :
    ∃ (m : ℕ) (f : PowerSeries K), m ≠ 0 ∧ ¬e ∣ m ∧
      c.onPositions m (Subfield.inclusion (targetPositions_le u.property) row.leadingCoeff *
        (-(u⁻¹^2))^row.natDegree) = seriesEmbedding m (expand e prime.ne_zero f) ∧
      (e=2 → row.natDegree ≤ f.order.toNat) ∧ (e=3 → 10*row.natDegree ≤ 9*f.order.toNat) := by
  obtain ⟨s,eqn,deg,coef⟩ := reciprocal_row L nz u h nu hn row rep target
  have field := reciprocal_field u.property nu h
  rw [← field] at p q
  have deriv := reciprocal_derivative_ne nu hn
  have chart : meromorphicGerm c.onRegular c.onRegular_injective u⁻¹ = uniformizer K^e := by rw [map_inv₀,mon]
  obtain ⟨m,f,hm,moving,H,dbl,trp⟩ := c.ramified_unit_pair_cost e prime w root u⁻¹ h deriv chart P Q unit p q L nz s eqn
  refine ⟨m,f,hm,moving,?_,?_,?_⟩
  · rw [coef]; exact H
  · rw [deg]; exact dbl
  · rw [deg]; exact trp

end
end CubicComponentBalance.Chart.SourceGerm
