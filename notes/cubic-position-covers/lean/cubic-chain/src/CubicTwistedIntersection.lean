import CubicRepresentedDescent
import CubicGenericDerivative

namespace CubicComponentBalance.Chart
open CubicOreDescent
noncomputable section

def targetPositions (u : Ambient) : Subfield Ambient :=
  Subfield.closure {embedChart (coefficient (x*y)),u}

private theorem parameter_mem : embedChart (coefficient (x*y)) ∈ positionField :=
  Subfield.subset_closure ⟨_,rfl⟩

theorem targetPositions_le {u : Ambient} (hu : u ∈ positionField) : targetPositions u ≤ positionField := by
  apply Subfield.closure_le.mpr
  rintro _ (rfl | rfl)
  · exact parameter_mem
  · exact hu

theorem twisted_commutator {u h a : Ambient} (hu : u ∈ positionField) (hh : h ∈ positionField)
    (ha : a ∈ positionField) : twistedMomentum u h*a-a*twistedMomentum u h =
    (positionDerivative u)⁻¹*positionDerivative a := by
  have hi := (positions_commute ha (positionField.inv_mem (positionDerivative_mem hu))).eq
  have hc := (positions_commute hh ha).eq
  unfold twistedMomentum
  rw [← mul_assoc a, hi, mul_assoc, mul_assoc, ← mul_sub]
  congr 1
  unfold positionDerivative
  rw [add_mul,mul_add,hc]
  abel

theorem stable_closure (s : Set Ambient) (V : Ambient)
    (gens : ∀ a ∈ s, V*a-a*V ∈ Subfield.closure s) : Stable (Subfield.closure s) V := by
  intro a ha
  let F := Subfield.closure s
  induction ha using Subfield.closure_induction with
  | mem a ha => exact gens a ha
  | one => simp
  | add a b _ _ ih jh => convert F.add_mem ih jh using 1; noncomm_ring
  | mul a b ha hb ih jh =>
    convert F.add_mem (F.mul_mem ih hb) (F.mul_mem ha jh) using 1; noncomm_ring
  | neg a _ ih => convert F.neg_mem ih using 1; noncomm_ring
  | inv a ha ih =>
    by_cases h : a=0
    · simp [h]
    have e : V*a⁻¹-a⁻¹*V = -(a⁻¹*(V*a-a*V)*a⁻¹) := by
      simp only [mul_sub,sub_mul,mul_assoc,mul_inv_cancel₀ h,mul_one,inv_mul_cancel_left₀ h,neg_sub]
    rw [e]
    exact F.neg_mem (F.mul_mem (F.mul_mem (F.inv_mem ha) ih) (F.inv_mem ha))

theorem target_stable {u h : Ambient} (hu : u ∈ positionField) (hh : h ∈ positionField)
    (hn : positionDerivative u ≠ 0) : Stable (targetPositions u) (twistedMomentum u h) := by
  let V := twistedMomentum u h
  have unit := twisted_unit_relation hu hh hn
  change Stable (targetPositions u) V
  apply stable_closure
  rintro a (rfl | ha)
  · rw [show V = twistedMomentum u h from rfl,twisted_commutator hu hh parameter_mem,
        derivative_on_chart,tangent_parameter,smul_zero,map_zero,map_zero,mul_zero]
    exact Subfield.zero_mem _
  · change a = u at ha
    subst a
    rw [show V = twistedMomentum u h from rfl,unit]
    exact Subfield.one_mem _

theorem finite_twisted_target {u h z : Ambient} (hu : u ∈ positionField) (hh : h ∈ positionField)
    (hn : positionDerivative u ≠ 0) (source : z ∈ polynomialRing positionField genericDerivative)
    (target : z ∈ generatedOverParameter u (twistedMomentum u h)) :
    z ∈ polynomialRing (targetPositions u) (twistedMomentum u h) := by
  let V := twistedMomentum u h
  let R := polynomialRing positionField V
  have coeff {a : Ambient} (ha : a ∈ positionField) : a ∈ R :=
    Subring.subset_closure (Set.mem_insert_of_mem _ ha)
  have hv : V ∈ R := Subring.subset_closure (Set.mem_insert _ _)
  have identity : genericDerivative = positionDerivative u*V-h := by
    simp [V, twistedMomentum,hn]
  have src : polynomialRing positionField genericDerivative ≤ R := by
    apply Subring.closure_le.mpr
    rintro a (rfl | ha)
    · rw [identity]
      exact R.sub_mem (R.mul_mem (coeff (positionDerivative_mem hu)) hv) (coeff hh)
    · exact coeff ha
  have unit := twisted_unit_relation hu hh hn
  have stableE : Stable positionField V := by
    intro a ha
    rw [show V = twistedMomentum u h from rfl,twisted_commutator hu hh ha]
    exact positionField.mul_mem (positionField.inv_mem (positionDerivative_mem hu)) (positionDerivative_mem ha)
  have stableF := target_stable hu hh hn
  have small : generatedOverParameter u V ≤ divisionRing (targetPositions u) V := by
    apply Subfield.closure_le.mpr
    intro a ha
    rcases ha with ha | ha | ha <;> rw [show a = _ from ha]
    · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Subfield.subset_closure (by simp : embedChart (coefficient (x*y)) ∈ ({embedChart (coefficient (x*y)),u} : Set Ambient))))
    · exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Subfield.subset_closure (by simp : u ∈ ({embedChart (coefficient (x*y)),u} : Set Ambient))))
    · exact Subfield.subset_closure (Set.mem_insert _ _)
  let constants : ℚ →+* Ambient := (embedChart.comp coefficient.toRingHom).comp MvPolynomial.C
  let : CharZero Ambient := charZero_of_injective_ringHom constants.injective
  exact represented_intersection (targetPositions_le hu) V u stableE stableF unit
    (fun _ ha => positions_commute ha hu) z (src source) (small target)

end
end CubicComponentBalance.Chart
