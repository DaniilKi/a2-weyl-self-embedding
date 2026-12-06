import CubicTransverseChart

namespace CubicComponentBalance.Chart
open MvPolynomial
noncomputable section

/-- Polynomial chart scalars with only x inverted. -/
def regularPositions : Subring Ambient :=
  Subring.closure (insert genericPosition (Set.range chartScalar))

theorem regularScalar (a : A) : chartScalar a ∈ regularPositions :=
  Subring.subset_closure (Set.mem_insert_of_mem _ ⟨a,rfl⟩)

theorem regularInverse : genericPosition ∈ regularPositions :=
  Subring.subset_closure (Set.mem_insert _ _)

theorem regularPositions_le : regularPositions ≤ positionField.toSubring := by
  apply Subring.closure_le.mpr
  rintro a (rfl | ⟨b,rfl⟩)
  · exact positionField.inv_mem (Subfield.subset_closure ⟨x,rfl⟩)
  · exact Subfield.subset_closure ⟨b,rfl⟩

theorem inverse_speed_regular : (chartScalar xSpeed)⁻¹ ∈ regularPositions := by
  simpa [xSpeed,map_neg,map_pow,genericPosition,chartScalar,inv_pow] using
    regularPositions.neg_mem (regularPositions.pow_mem regularInverse 2)

theorem inverse_transverse_regular : (chartScalar transverseFactor)⁻¹ ∈ regularPositions := by
  have h3 : (3 : Ambient)⁻¹ = chartScalar (C (1/3 : ℚ)) := by
    let f : ℚ →+* Ambient := chartScalar.comp C
    change (3 : Ambient)⁻¹ = f (1/3)
    rw [one_div,map_inv₀,map_ofNat]
  unfold transverseFactor
  rw [map_neg,map_mul,map_ofNat,map_pow,inv_neg, mul_inv_rev,← inv_pow,h3]
  exact regularPositions.neg_mem (regularPositions.mul_mem (regularPositions.pow_mem regularInverse 2) (regularScalar _))

private theorem stable_regular (V : Ambient)
    (base : ∀ a, V*chartScalar a-chartScalar a*V ∈ regularPositions)
    (inverse : V*genericPosition-genericPosition*V ∈ regularPositions)
    (a : Ambient) (ha : a ∈ regularPositions) : V*a-a*V ∈ regularPositions := by
  induction ha using Subring.closure_induction with
  | mem a ha =>
    rcases ha with rfl | ⟨b,rfl⟩
    · exact inverse
    · exact base b
  | zero => simp
  | one => simp
  | add a b _ _ ih jh => convert regularPositions.add_mem ih jh using 1; noncomm_ring
  | neg a _ ih => convert regularPositions.neg_mem ih using 1; noncomm_ring
  | mul a b ha hb ih jh =>
    convert regularPositions.add_mem (regularPositions.mul_mem ih hb) (regularPositions.mul_mem ha jh) using 1
    noncomm_ring

theorem transverse_regular (a : Ambient) (ha : a ∈ regularPositions) :
    transverse*a-a*transverse ∈ regularPositions := by
  apply stable_regular _ _ _ a ha
  · intro b
    rw [transverse_scalar]
    exact regularPositions.mul_mem inverse_transverse_regular (regularScalar _)
  · have hx := transverse_scalar x
    rw [show pderiv 1 x = 0 by simp [x,pderiv_X],map_zero,mul_zero] at hx
    have comm : Commute transverse (chartScalar x) := sub_eq_zero.mp hx
    exact (sub_eq_zero.mpr comm.inv_right₀.eq) ▸ regularPositions.zero_mem

theorem derivative_regular (a : Ambient) (ha : a ∈ regularPositions) :
    positionDerivative a ∈ regularPositions := by
  apply stable_regular _ _ _ a ha
  · intro b
    change positionDerivative (embedChart (coefficient b)) ∈ regularPositions
    rw [derivative_on_chart]; exact regularScalar _
  · rw [derivative_position_relation]; exact regularPositions.one_mem

end
end CubicComponentBalance.Chart
