import CubicReciprocalMomentum
import CubicRationalScalarGerm

namespace CubicComponentBalance.Chart
attribute [-instance] positionFieldComm
noncomputable section
private theorem row_nonzero (L : longitudinal) (nz : L ≠ 0) (v h : Ambient)
    (p : Polynomial (targetPositions v))
    (rep : embedChart L = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum v h)^i) :
    p ≠ 0 := by
  intro hz
  subst p
  simp only [Polynomial.coeff_zero,Subfield.coe_zero,zero_mul,Finset.sum_const_zero] at rep
  exact nz ((map_eq_zero_iff _ embedChart_injective).mp rep)


private theorem reciprocal_inclusions {D : Type*} [DivisionRing D] (F E G : Subfield D)
    (leE : E ≤ F) (leG : G ≤ F) (x : F) (y : E) (z : G) (n : ℕ)
    (eqn : (y:D)*(-((x:D)⁻¹^2))^n=z) :
    Subfield.inclusion leE y * (-(x⁻¹^2))^n = Subfield.inclusion leG z := Subtype.ext eqn

theorem reciprocal_row (L : longitudinal) (nz : L ≠ 0) (u h : positionField)
    (nu : u.val ≠ 0) (hn : positionDerivative u ≠ 0) (row : Polynomial (targetPositions u))
    (rep : embedChart L = ∑ i ∈ Finset.range (row.natDegree+1), (row.coeff i : Ambient)*(twistedMomentum u h)^i)
    (target : embedChart L ∈ generatedOverParameter u (twistedMomentum u h)) :
    ∃ s : Polynomial (targetPositions u.val⁻¹), (embedChart L =
      ∑ i ∈ Finset.range (s.natDegree+1), (s.coeff i : Ambient)*(twistedMomentum u.val⁻¹ h)^i) ∧
      row.natDegree=s.natDegree ∧
      Subfield.inclusion (targetPositions_le u.property) row.leadingCoeff * (-(u⁻¹^2))^row.natDegree =
        Subfield.inclusion (targetPositions_le (positionField.inv_mem u.property)) s.leadingCoeff := by
  rw [← reciprocal_field u.property nu h] at target
  obtain ⟨s,eqn⟩ := regular_twisted_expression L (positionField.inv_mem u.property) h.property (reciprocal_derivative_ne nu hn) target
  obtain ⟨deg,lead⟩ := reciprocal_principal L u.property h.property nu hn row (row_nonzero L nz _ _ row rep) rep s
    (row_nonzero L nz _ _ s eqn) eqn
  exact ⟨s,eqn,deg,reciprocal_inclusions positionField _ _ _ _ u _ _ _ lead⟩

end
end CubicComponentBalance.Chart
