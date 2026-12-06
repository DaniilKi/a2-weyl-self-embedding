import CubicSourceInfinity
import CubicFactoredPullback

namespace CubicComponentBalance.Chart.SourceGerm
open CubicRamification Polynomial Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem finite_fibre_index (N D : Polynomial K) (a : K) (b : Option K)
    (red : D.eval a = 0 → N.eval a ≠ 0) (root : (pointFactor N D b).eval a = 0) :
    fibreValue N D a = b ∧ fibreIndex N D a = (pointFactor N D b).rootMultiplicity a := by
  cases b with
  | none => exact ⟨by simp [fibreValue,show D.eval a=0 from root],
      by simp [fibreIndex,show D.eval a=0 from root,pointFactor]⟩
  | some b =>
    have eqn : N.eval a=b*D.eval a := by simpa [pointFactor,sub_eq_zero] using root
    have dn : D.eval a ≠ 0 := fun z => red z (by simpa [z] using eqn)
    have val := (div_eq_iff dn).mpr eqn
    simp [fibreValue,fibreIndex,dn,val,pointFactor]

/-- If a homogeneous fibre contains source infinity, its exact multiplicity
there is the degree deficit of that particular fibre polynomial. -/
theorem infinity_fibre_order (N D : Polynomial K) (dn : D ≠ 0) (nc : ∀ b : K, N-C b*D ≠ 0)
    (b : Option K) :
    let d := max N.natDegree D.natDegree
    let F := pointFactor N D b
    F.natDegree < d → infinityIndex N D = d-F.natDegree := by
  intro d F lt
  have nz : F ≠ 0 := by cases b with | none => exact dn | some b => exact nc b
  have atZero (p : Polynomial K) : (reflect d p).eval 0 = p.coeff d := by
    rw [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero]
  have reduced : (reflect d D).eval 0 = 0 → (reflect d N).eval 0 ≠ 0 := by
    rw [atZero,atZero]
    have nn : N ≠ 0 := by simpa using nc 0
    rcases le_total N.natDegree D.natDegree with le|le
    · rw [show d = D.natDegree from max_eq_right le,coeff_natDegree]; intro h; exact (leadingCoeff_ne_zero.mpr dn h).elim
    · rw [show d = N.natDegree from max_eq_left le,coeff_natDegree]; exact fun _ => leadingCoeff_ne_zero.mpr nn
  have commute : pointFactor (reflect d N) (reflect d D) b = reflect d F := by
    cases b with
    | none => rfl
    | some b => simp [F,pointFactor,reflect_sub,reflect_C_mul]
  have root : (pointFactor (reflect d N) (reflect d D) b).eval 0 = 0 := by
    rw [commute,atZero]; exact coeff_eq_zero_of_natDegree_lt lt
  have localOrder := (finite_fibre_index _ _ _ _ reduced root).2
  rw [reciprocal_source_index N D dn nc,commute] at localOrder
  exact localOrder.trans (reflected_multiplicity F nz d lt.le)

end
end CubicComponentBalance.Chart.SourceGerm
