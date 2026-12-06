import CubicBranchPolynomial
import Mathlib.Tactic

namespace CubicRamification
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem swap_branch (N D : Polynomial K) : branchPolynomial N D = -(branchPolynomial D N) := by
  unfold branchPolynomial
  ring

theorem pole_branch_order (N D : Polynomial K) (a : K)
    (dn : D ≠ 0) (pole : D.eval a = 0) (unit : N.eval a ≠ 0) :
    (branchPolynomial N D).rootMultiplicity a = D.rootMultiplicity a - 1 := by
  have nz : D-C (0:K)*N ≠ 0 := by simpa using dn
  have h := finite_branch_order D N a 0 nz (by simpa using pole) unit
  simp only [map_zero,zero_mul,sub_zero] at h
  rw [swap_branch]
  by_cases w : branchPolynomial D N = 0
  · simpa [w] using h
  · rw [← neg_one_mul,rootMultiplicity_mul (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) w)]
    rw [rootMultiplicity_eq_zero (show ¬ IsRoot (-1 : Polynomial K) a by simp [IsRoot]),zero_add]
    exact h

/-- With the two polynomial degrees unequal, the leading term of N'D−ND'
has coefficient (deg N−deg D) times the product of the leading coefficients. -/
theorem branch_degree_of_lt (P D : Polynomial K) (pn : P ≠ 0) (lt : P.natDegree < D.natDegree) :
    (branchPolynomial P D).natDegree + 1 = P.natDegree + D.natDegree := by
  have dn : D ≠ 0 := fun z => by simpa [z] using lt
  have dd : D.natDegree ≠ 0 := by omega
  have d' : D.derivative ≠ 0 := derivative_ne_zero.mpr dd
  by_cases c : P.natDegree = 0
  · have zero := derivative_eq_zero.mpr c
    rw [branchPolynomial,zero,zero_mul,zero_sub,natDegree_neg,natDegree_mul pn d',natDegree_derivative]
    omega
  have p' : P.derivative ≠ 0 := derivative_ne_zero.mpr c
  let m := P.natDegree + D.natDegree - 1
  have h₁ : (P.derivative * D).natDegree = m := by rw [natDegree_mul p' dn,natDegree_derivative]; dsimp [m]; omega
  have h₂ : (P * D.derivative).natDegree = m := by rw [natDegree_mul pn d',natDegree_derivative]; dsimp [m]; omega
  have coeff : (branchPolynomial P D).coeff m ≠ 0 := by
    rw [branchPolynomial,coeff_sub,← h₁,coeff_natDegree,h₁,← h₂,coeff_natDegree,
      leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_derivative,leadingCoeff_derivative]
    have diff : (P.natDegree : K) - D.natDegree ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast lt.ne)
    convert mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr pn) (leadingCoeff_ne_zero.mpr dn)) diff using 1 <;> ring
  have deg : (branchPolynomial P D).natDegree = m :=
    natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_sub_le _ _).trans (by rw [h₁,h₂,max_self])) coeff
  rw [deg]
  dsimp [m]
  omega

end
end CubicRamification
