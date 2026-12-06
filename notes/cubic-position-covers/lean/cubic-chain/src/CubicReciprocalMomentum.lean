import CubicLongitudinalDescent
import CubicGermOrder

namespace CubicComponentBalance.Chart
open CubicPrincipalCoefficient
noncomputable section

private theorem bracket_inverse {D : Type*} [DivisionRing D] (u V : D) (nu : u ≠ 0) :
    V*u⁻¹-u⁻¹*V = -(u⁻¹*(V*u-u*V)*u⁻¹) := by
  simp only [mul_sub,sub_mul,mul_assoc,mul_inv_cancel₀ nu,mul_one,inv_mul_cancel_left₀ nu,neg_sub]

theorem reciprocal_derivative (u : Ambient) (nu : u ≠ 0) :
    positionDerivative u⁻¹ = -(u⁻¹*positionDerivative u*u⁻¹) := bracket_inverse u genericDerivative nu

theorem reciprocal_derivative_ne {u : Ambient} (nu : u ≠ 0) (hn : positionDerivative u ≠ 0) :
    positionDerivative u⁻¹ ≠ 0 := by
  rw [reciprocal_derivative u nu]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero nu) hn) (inv_ne_zero nu))

theorem reciprocal_momentum {u : Ambient} (hu : u ∈ positionField) (nu : u ≠ 0) (h : Ambient) :
    twistedMomentum u⁻¹ h = -(u^2)*twistedMomentum u h := by
  have comm := (positions_commute (positionField.inv_mem (positionDerivative_mem hu)) hu).eq
  simp only [twistedMomentum,reciprocal_derivative u nu,inv_neg,mul_inv_rev,inv_inv,neg_mul,pow_two]
  simp only [mul_assoc]; rw [← mul_assoc (positionDerivative u)⁻¹,comm,mul_assoc]
  
private theorem reciprocal_inclusion {u : Ambient} (hu : u ∈ positionField) (nu : u ≠ 0) (h : Ambient) :
    generatedOverParameter u⁻¹ (twistedMomentum u⁻¹ h) ≤ generatedOverParameter u (twistedMomentum u h) := by
  let S := generatedOverParameter u (twistedMomentum u h)
  have base : embedChart (coefficient (x*y)) ∈ S := Subfield.subset_closure (Set.mem_insert _ _)
  have pos : u ∈ S := Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have V : twistedMomentum u h ∈ S := Subfield.subset_closure (by simp)
  apply Subfield.closure_le.mpr
  rintro z (rfl | rfl | hz)
  · exact base
  · exact S.inv_mem pos
  · change z = twistedMomentum u⁻¹ h at hz
    rw [hz,reciprocal_momentum hu nu]
    exact S.mul_mem (S.neg_mem (S.pow_mem pos 2)) V

theorem reciprocal_field {u : Ambient} (hu : u ∈ positionField) (nu : u ≠ 0) (h : Ambient) :
    generatedOverParameter u⁻¹ (twistedMomentum u⁻¹ h) = generatedOverParameter u (twistedMomentum u h) := by
  apply le_antisymm (reciprocal_inclusion hu nu h)
  simpa only [inv_inv] using reciprocal_inclusion (positionField.inv_mem hu) (inv_ne_zero nu) h

/-- Inverting the target coordinate preserves differential order and transforms
the leading coefficient by the j-th power of the reciprocal Jacobian. -/
theorem reciprocal_principal (P : longitudinal) {u h : Ambient}
    (hu : u ∈ positionField) (hh : h ∈ positionField) (nu : u ≠ 0) (hn : positionDerivative u ≠ 0)
    (p : Polynomial (targetPositions u)) (pn : p ≠ 0)
    (rep : embedChart P = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i)
    (q : Polynomial (targetPositions u⁻¹)) (qn : q ≠ 0)
    (req : embedChart P = ∑ i ∈ Finset.range (q.natDegree+1), (q.coeff i : Ambient)*(twistedMomentum u⁻¹ h)^i) :
    p.natDegree=q.natDegree ∧ (p.leadingCoeff : Ambient)*(-(u⁻¹^2))^p.natDegree = q.leadingCoeff := by
  let constants : ℚ →+* Ambient := (embedChart.comp coefficient.toRingHom).comp MvPolynomial.C
  let : CharZero Ambient := charZero_of_injective_ringHom constants.injective
  have invmem := positionField.inv_mem hu
  have c := positionField.neg_mem (positionField.pow_mem invmem 2)
  have br : bracket u⁻¹ (twistedMomentum u h) = -(u⁻¹^2) := by
    change _*u⁻¹-u⁻¹*_ = _
    rw [bracket_inverse u _ nu,twisted_unit_relation hu hh hn,mul_one,pow_two]
  exact compare_orders u⁻¹ _ _ _ br (twisted_unit_relation invmem hh (reciprocal_derivative_ne nu hn))
    (positions_commute c invmem) (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero nu)))
    (fun i => (p.coeff i : Ambient)) (fun i => (q.coeff i : Ambient))
    (fun i => positions_commute (targetPositions_le hu (p.coeff i).property) invmem)
    (fun i => positions_commute (targetPositions_le invmem (q.coeff i).property) invmem)
    _ _ (fun hz => Polynomial.leadingCoeff_ne_zero.mpr pn (Subtype.ext hz))
    (fun hz => Polynomial.leadingCoeff_ne_zero.mpr qn (Subtype.ext hz)) (rep.symm.trans req)

end
end CubicComponentBalance.Chart

