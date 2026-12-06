import CubicTwistedIntersection
import CubicTransverseCentralizer
import CubicRegularPositions

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis DifferentialOperators PolynomialOperators MvPolynomial CubicOreDescent
noncomputable section

def longitudinalRing := Subring.closure (insert genericDerivative (regularPositions : Set Ambient))
private abbrev fullRing := Subring.closure (insert transverse (longitudinalRing : Set Ambient))

private theorem position_mem {a : Ambient} (ha : a ∈ regularPositions) : a ∈ longitudinalRing :=
  Subring.subset_closure (Set.mem_insert_of_mem _ ha)
private theorem scalar_position (a : A) : chartScalar a ∈ positionField := Subfield.subset_closure ⟨a,rfl⟩
private theorem longitudinal_mem {a : Ambient} (ha : a ∈ longitudinalRing) : a ∈ fullRing :=
  Subring.subset_closure (Set.mem_insert_of_mem _ ha)
private theorem generic_mem : genericDerivative ∈ longitudinalRing :=
  Subring.subset_closure (Set.mem_insert _ _)

private theorem full_chart (P : DiffOp ℚ 2) : embedDifferential P ∈ fullRing := by
  have scalar (a : A) := longitudinal_mem (position_mem (regularScalar a))
  have dq : chartPartial 1 ∈ fullRing := by
    rw [← transverse_scaled]
    exact fullRing.mul_mem (scalar _) (Subring.subset_closure (Set.mem_insert _ _))
  have dx : chartPartial 0 ∈ fullRing := by
    have hs : chartScalar xSpeed ≠ 0 := scalar_ne (by simp [xSpeed,x])
    have id : chartPartial 0 = (chartScalar xSpeed)⁻¹*(genericDerivative-chartScalar qSpeed*chartPartial 1) := by
      rw [generic_in_partials,add_sub_cancel_right,inv_mul_cancel_left₀ hs]
    rw [id]
    exact fullRing.mul_mem (longitudinal_mem (position_mem inverse_speed_regular))
      (fullRing.sub_mem (longitudinal_mem generic_mem) (fullRing.mul_mem (scalar _) dq))
  have mem : P ∈ Algebra.adjoin ℚ (Set.range (multiplicationAlgHom ℚ A) ∪
    Set.range fun i : Fin 2 => derivationElem (pderiv i : Derivation ℚ A A)) := by
    rw [PolynomialOperators.adjoin_eq_top]; trivial
  induction mem using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨b,rfl⟩ | ⟨i,rfl⟩
    · exact scalar b
    · fin_cases i
      · exact dx
      · exact dq
  | algebraMap c =>
    have eqn := (multiplicationAlgHom ℚ A).commutes c
    rw [← eqn]
    exact scalar _
  | add a b _ _ ih jh => rw [embedDifferential.map_add a b]; exact fullRing.add_mem ih jh
  | mul a b _ _ ih jh => rw [embedDifferential.map_mul a b]; exact fullRing.mul_mem ih jh

/-- A chart-regular longitudinal operator needs only powers of x in its source denominators. -/
theorem longitudinal_regular (P : longitudinal) : embedChart P ∈ longitudinalRing := by
  have stable (a : Ambient) (ha : a ∈ longitudinalRing) : transverse*a-a*transverse ∈ longitudinalRing := by
    induction ha using Subring.closure_induction with
    | mem a ha =>
      rcases ha with rfl | ha
      · rw [transverse_generic.eq,sub_self]; exact longitudinalRing.zero_mem
      · exact position_mem (transverse_regular a ha)
    | one => simp
    | zero => simp
    | add a b _ _ ih jh => convert longitudinalRing.add_mem ih jh using 1; noncomm_ring
    | neg a _ ih => convert longitudinalRing.neg_mem ih using 1; noncomm_ring
    | mul a b ha hb ih jh =>
      convert longitudinalRing.add_mem (longitudinalRing.mul_mem ih hb) (longitudinalRing.mul_mem ha jh) using 1
      noncomm_ring
  let r := chartScalar (x*y)
  have const (a : Ambient) (ha : a ∈ longitudinalRing) : Commute a r := by
    induction ha using Subring.closure_induction with
    | mem a ha =>
      rcases ha with rfl | ha
      · apply sub_eq_zero.mp
        change positionDerivative (embedChart (coefficient (x*y))) = 0
        rw [derivative_on_chart,tangent_parameter,smul_zero,map_zero,map_zero]
      · exact positions_commute (regularPositions_le ha) (scalar_position _)
    | one => exact Commute.one_left _
    | zero => exact Commute.zero_left _
    | add _ _ _ _ ih jh => exact ih.add_left jh
    | neg _ _ ih => exact ih.neg_left
    | mul _ _ _ _ ih jh => exact ih.mul_left jh
  let : CharZero Ambient := charZero_of_injective_ringHom (chartScalar.comp (C : ℚ →+* A)).injective
  apply transverse_centralizer longitudinalRing transverse r stable transverse_parameter const
  · exact full_chart ⟨P.val,P.property.1⟩
  · apply Commute.map _ embedChart
    apply Subtype.ext
    exact ((Subalgebra.mem_centralizer_iff ℚ).mp P.property.2 _ (Set.mem_singleton _)).symm

theorem longitudinal_finite (P : longitudinal) : embedChart P ∈ polynomialRing positionField genericDerivative := by
  apply Subring.closure_mono _ (longitudinal_regular P)
  exact Set.insert_subset_insert (a := genericDerivative) regularPositions_le

theorem regular_twisted_target (P : longitudinal) {u h : Ambient} (hu : u ∈ positionField)
    (hh : h ∈ positionField) (hn : positionDerivative u ≠ 0)
    (target : embedChart P ∈ generatedOverParameter u (twistedMomentum u h)) :
    embedChart P ∈ polynomialRing (targetPositions u) (twistedMomentum u h) :=
  finite_twisted_target hu hh hn (longitudinal_finite P) target

/-- Finite left-normal expression in the actual target coordinate and twisted momentum. -/
theorem regular_twisted_expression (P : longitudinal) {u h : Ambient} (hu : u ∈ positionField)
    (hh : h ∈ positionField) (hn : positionDerivative u ≠ 0)
    (target : embedChart P ∈ generatedOverParameter u (twistedMomentum u h)) :
    ∃ p : Polynomial (targetPositions u), embedChart P =
      ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i := by
  have mem := regular_twisted_target P hu hh hn target
  rw [polynomialRing_eq_range _ _ (target_stable hu hh hn)] at mem
  obtain ⟨op,eqn⟩ := mem
  obtain ⟨p,rfl⟩ := AlgebraicAnalysis.OreAssociativity.normalForm_surjective _ op
  exact ⟨p,eqn.symm.trans (evaluate_normal _ _ _ p)⟩

end
end CubicComponentBalance.Chart

