import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Ring

namespace CubicRamification
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The numerator of the derivative of the rational function N/D. -/
def branchPolynomial (N D : Polynomial K) : Polynomial K := N.derivative * D - N * D.derivative

private theorem order_at_zero_fibre (P D : Polynomial K) (a : K)
    (pn : P ≠ 0) (root : P.eval a = 0) (unit : D.eval a ≠ 0) :
    (branchPolynomial P D).rootMultiplicity a = P.rootMultiplicity a - 1 := by
  obtain ⟨G,factor,nd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn a
  have gn : G.eval a ≠ 0 := fun z => nd (dvd_iff_isRoot.mpr z)
  have pos := (rootMultiplicity_pos pn).mpr root
  generalize eqn : P.rootMultiplicity a = m at factor pos ⊢
  cases m with
  | zero => omega
  | succ n =>
    let H := C ((n+1 : ℕ) : K) * G * D + (X-C a) * (G.derivative*D - G*D.derivative)
    have residue : H.eval a ≠ 0 := by
      simpa [H] using mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n+1 : ℕ) : K) ≠ 0) gn) unit
    have hn : H ≠ 0 := by rintro z; exact residue (by rw [z,eval_zero])
    have W : branchPolynomial P D = H * (X-C a)^n := by
      rw [branchPolynomial,factor,derivative_mul,derivative_X_sub_C_pow,Nat.add_one_sub_one,pow_succ]
      dsimp [H]
      ring
    rw [W,rootMultiplicity_mul_X_sub_C_pow hn,rootMultiplicity_eq_zero residue,zero_add,Nat.add_one_sub_one]

/-- At a finite target value the multiplicity of the derivative numerator
is exactly one less than the local fibre degree, even for a simple point. -/
theorem finite_branch_order (N D : Polynomial K) (a b : K)
    (nonconstant : N-C b*D ≠ 0) (value : N.eval a = b*D.eval a) (unit : D.eval a ≠ 0) :
    (branchPolynomial N D).rootMultiplicity a = (N-C b*D).rootMultiplicity a - 1 := by
  have eqn : branchPolynomial (N-C b*D) D = branchPolynomial N D := by
    simp only [branchPolynomial,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add]
    ring
  rw [← eqn]
  exact order_at_zero_fibre _ _ a nonconstant (by simp [value]) unit

end
end CubicRamification
