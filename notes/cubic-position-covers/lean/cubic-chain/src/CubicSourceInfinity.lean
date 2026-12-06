import CubicBranchProfile
import Mathlib.Algebra.Polynomial.Reverse

namespace CubicRamification
open Polynomial CubicComponentBalance.Chart.SourceGerm
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem reflect_at_zero (p : Polynomial K) (d : ℕ) : (reflect d p).eval 0 = p.coeff d := by
  rw [← coeff_zero_eq_eval_zero,coeff_reflect,revAt_zero]

theorem reflected_multiplicity (p : Polynomial K) (pn : p ≠ 0) (d : ℕ) (le : p.natDegree ≤ d) :
    (reflect d p).rootMultiplicity 0 = d - p.natDegree := by
  have unit : ¬ (reflect p.natDegree p).IsRoot 0 := by
    rw [IsRoot,reflect_at_zero,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr pn
  let k := d - p.natDegree
  have id := reflect_mul p (1 : Polynomial K) (F := p.natDegree) (G := k) le_rfl (by simp)
  rw [mul_one,show p.natDegree+k=d by dsimp [k]; omega] at id
  have one : reflect k (1 : Polynomial K) = X^k := by simpa only [map_one,one_mul] using reflect_C (1:K) k
  rw [id,one]
  simpa only [map_zero,sub_zero,rootMultiplicity_eq_zero unit,zero_add] using
    (rootMultiplicity_mul_X_sub_C_pow (a := (0:K)) (n := k)
      (show reflect p.natDegree p ≠ 0 from fun z => unit (by simp [z,IsRoot])))

/-- The index assigned to infinity is exactly the finite fibre multiplicity
at zero in the reversed homogeneous coordinate on the source. -/
theorem reciprocal_source_index (N D : Polynomial K) (dn : D ≠ 0)
    (nc : ∀ b : K, N-C b*D ≠ 0) :
    let d := max N.natDegree D.natDegree
    fibreIndex (reflect d N) (reflect d D) 0 = infinityIndex N D := by
  intro d
  have nn : N ≠ 0 := by simpa using nc 0
  by_cases lo : N.natDegree < D.natDegree
  · have dd : d = D.natDegree := max_eq_right lo.le
    have denom : (reflect d D).eval 0 ≠ 0 := by rw [reflect_at_zero,dd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr dn
    have num : (reflect d N).eval 0 = 0 := by rw [reflect_at_zero,dd]; exact coeff_eq_zero_of_natDegree_lt lo
    rw [fibreIndex,ite_eq_right denom,num,zero_div,map_zero,zero_mul,sub_zero,infinityIndex,ite_eq_left lo,dd]
    exact reflected_multiplicity N nn _ lo.le
  by_cases hi : D.natDegree < N.natDegree
  · have dd : d = N.natDegree := max_eq_left hi.le
    have denom : (reflect d D).eval 0 = 0 := by rw [reflect_at_zero,dd]; exact coeff_eq_zero_of_natDegree_lt hi
    rw [fibreIndex,ite_eq_left denom,infinityIndex,ite_eq_right lo,ite_eq_left hi,dd]
    exact reflected_multiplicity D dn _ hi.le
  have same : N.natDegree = D.natDegree := by omega
  have dd : d = D.natDegree := max_eq_right same.le
  have denom : (reflect d D).eval 0 = D.leadingCoeff := by rw [reflect_at_zero,dd,coeff_natDegree]
  have num : (reflect d N).eval 0 = N.leadingCoeff := by rw [reflect_at_zero,dd,← same,coeff_natDegree]
  rw [fibreIndex,ite_eq_right (denom ▸ leadingCoeff_ne_zero.mpr dn),num,denom,
    ← reflect_C_mul,← reflect_sub,infinityIndex,ite_eq_right lo,ite_eq_right hi,dd]
  exact reflected_multiplicity _ (nc _) _ ((natDegree_sub_le _ _).trans
    ((max_le_max_left _ (natDegree_C_mul_le _ _)).trans_eq dd))

end
end CubicRamification
