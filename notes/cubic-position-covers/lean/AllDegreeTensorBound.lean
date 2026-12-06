import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace AllDegreeTensorBound
open Polynomial

/-- At a covered ramification of index e, a noninvariant pole of order l
and a nontrivial orbit of size s impose at least j target zeros. -/
theorem local_tensor_cost (e l s j : ℕ) (he : 1 ≤ e) (hl : 2 ≤ l) (hs : 2 ≤ s) :
    e*j ≤ (e-1)*j + l*(j-j/s) := by
  have half : j/s ≤ j/2 := Nat.div_le_div_left hs (by decide)
  have enough : j ≤ 2*(j-j/s) := by omega
  have mult := Nat.mul_le_mul_right (j-j/s) hl
  have ident : (e-1)*j+j=e*j := by
    simpa [Nat.add_mul] using congrArg (fun a : ℕ => a*j) (show e-1+1=e by omega)
  omega

/-- On an affine coordinate of the target projective line, vanishing to order
j at each of two distinct marks leaves exactly one line of degree ≤ 2j
sections. The zero section and j=0 are included. -/
theorem two_marks {K : Type*} [Field K] {a b : K} (hab : a ≠ b)
    (j : ℕ) (p : K[X]) (degree : p.natDegree ≤ 2*j)
    (ha : (X-C a)^j ∣ p) (hb : (X-C b)^j ∣ p) :
    ∃ c : K, p = C c * ((X-C a)^j*(X-C b)^j) := by
  let t : K[X] := (X-C a)^j*(X-C b)^j
  have hc := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  obtain ⟨q,hq⟩ := (hc.pow_left.pow_right).mul_dvd ha hb
  change p=t*q at hq
  have tn : t ≠ 0 := by
    dsimp [t]; exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) (pow_ne_zero _ (X_sub_C_ne_zero b))
  have td : t.natDegree = 2*j := by
    dsimp [t]
    rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) (pow_ne_zero _ (X_sub_C_ne_zero b))]
    simp [natDegree_pow,two_mul]
  by_cases h : q=0
  · exact ⟨0, by simp [hq,h]⟩
  rw [hq,natDegree_mul tn h,td] at degree
  have eq := eq_C_of_natDegree_eq_zero (show q.natDegree=0 by omega)
  exact ⟨q.coeff 0, by change p=C (q.coeff 0)*t; rw [hq,← eq,mul_comm]⟩

/-- A square array of ordered monomials already contradicts linear growth.
When both generators have order at
most m, the exponents 0,...,2m leave a strict gap for every positive m. -/
theorem no_independent_square (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (m : ℕ) (hm : 0 < m)
    (dim : Module.finrank K V ≤ 4*m^2 + 1)
    (words : Fin (2*m+1) × Fin (2*m+1) → V) :
    ¬ LinearIndependent K words := by
  intro li
  have count := li.fintype_card_le_finrank
  simp only [Fintype.card_prod,Fintype.card_fin] at count
  nlinarith

#print axioms local_tensor_cost
#print axioms two_marks
#print axioms no_independent_square
end AllDegreeTensorBound
