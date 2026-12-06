import CubicBranchDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace CubicRamification
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The degree gap at the source point infinity. In the equal-degree
case first subtract the finite limiting value from the target. -/
def infinityIndex (N D : Polynomial K) : ℕ :=
  if N.natDegree < D.natDegree then D.natDegree - N.natDegree
  else if D.natDegree < N.natDegree then N.natDegree - D.natDegree
  else D.natDegree - (N - C (N.leadingCoeff / D.leadingCoeff) * D).natDegree

/-- Projective ramification total on a rational line. Finite critical points
are counted by the roots of N'D−ND', and the degree gap counts infinity. -/
theorem projective_branch_total [IsAlgClosed K] (N D : Polynomial K) (dn : D ≠ 0)
    (nc : ∀ b : K, N - C b * D ≠ 0) :
    (branchPolynomial N D).roots.card + (infinityIndex N D - 1) + 2 =
      2 * max N.natDegree D.natDegree := by
  rw [IsAlgClosed.card_roots_eq_natDegree]
  have nn : N ≠ 0 := by simpa using nc 0
  by_cases lo : N.natDegree < D.natDegree
  · have := branch_degree_of_lt N D nn lo
    rw [infinityIndex,if_pos lo,max_eq_right lo.le]
    omega
  by_cases hi : D.natDegree < N.natDegree
  · have h := branch_degree_of_lt D N dn hi
    have swap : branchPolynomial N D = -(branchPolynomial D N) := by unfold branchPolynomial; ring
    rw [swap,natDegree_neg,infinityIndex,if_neg lo,if_pos hi,max_eq_left hi.le]
    omega
  have same : N.natDegree = D.natDegree := by omega
  let b := N.leadingCoeff / D.leadingCoeff
  have bn : b ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr nn) (leadingCoeff_ne_zero.mpr dn)
  have cancel : (N-C b*D).natDegree < D.natDegree := by
    rw [← same]
    apply natDegree_lt_natDegree (nc b)
    refine degree_sub_lt_left ?_ nn ?_
    · rw [degree_C_mul bn,degree_eq_natDegree nn,degree_eq_natDegree dn,same]
    · rw [leadingCoeff_mul,leadingCoeff_C]
      exact (div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr dn)).symm
  have shift : branchPolynomial (N-C b*D) D = branchPolynomial N D := by
    simp only [branchPolynomial,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add]
    ring
  have h := branch_degree_of_lt (N-C b*D) D (nc b) cancel
  rw [shift] at h
  rw [infinityIndex,if_neg lo,if_neg hi,max_eq_right same.le]
  change _ + (D.natDegree - (N-C b*D).natDegree - 1) + 2 = _
  omega

/-- For degree three the total excess of the local indices is four. -/
theorem cubic_branch_total [IsAlgClosed K] (N D : Polynomial K) (dn : D ≠ 0)
    (nc : ∀ b : K, N-C b*D ≠ 0) (degree : max N.natDegree D.natDegree = 3) :
    (branchPolynomial N D).roots.card + (infinityIndex N D - 1) = 4 := by
  have total := projective_branch_total N D dn nc
  rw [degree] at total
  omega

end
end CubicRamification
