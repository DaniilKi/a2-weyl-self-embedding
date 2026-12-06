import DescentProjectiveShift

namespace CubicDescentAssembly.ProjectiveShift
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The order is [positive,negative]. On an input z^n the first product
samples the positive row at n-m, and the reverse samples the negative row
at n+m. Some nonnegative monomial detects the difference from identity. -/
theorem some_monomial_detects_diagonal {ι : Type*} (T : Finset ι)
    (m : ι → ℕ) (a b : ι → ℤ → K[X]) (c : ι → K) (twist : K)
    (ha : ∀ k ∈ T, ChartRegular (a k) twist)
    (hb : ∀ k ∈ T, ChartRegular (b k) twist) :
    ∃ n : ℕ, T.sum (fun k =>
      c k * ((a k (m k : ℤ)).eval ((n : K) - (m k : K)) *
        (b k (-(m k : ℤ))).eval (n : K) -
        (a k (m k : ℤ)).eval (n : K) *
        (b k (-(m k : ℤ))).eval ((n : K) + (m k : K)))) ≠ 1 := by
  by_contra! h
  apply regular_opposite_diagonal_ne_one T m a b c twist ha hb
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
  rintro _ ⟨n,rfl⟩
  simp only [eval_finsetSum,eval_sub,eval_mul,eval_comp,eval_add,eval_X,eval_C,eval_one]
  rw [← h n]
  apply Finset.sum_congr rfl
  intro k _
  rw [show (n : K) + (m k : K) + -(m k : K) = (n : K) by ring]
  simp only [sub_eq_add_neg]
  ring

end
end CubicDescentAssembly.ProjectiveShift

#check CubicDescentAssembly.ProjectiveShift.roots_of_chartRegular
#check CubicDescentAssembly.ProjectiveShift.regular_opposite_diagonal_ne_one
#print axioms CubicDescentAssembly.ProjectiveShift.roots_of_chartRegular
#print axioms CubicDescentAssembly.ProjectiveShift.regular_opposite_diagonal_ne_one
#print axioms CubicDescentAssembly.ProjectiveShift.some_monomial_detects_diagonal

