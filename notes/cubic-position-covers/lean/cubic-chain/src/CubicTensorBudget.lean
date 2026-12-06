import CubicDescentBounds
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace CubicDescentBounds
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem denominator_degree_zero {D : Polynomial K} (regular : ∀ b : K, D.eval b ≠ 0) :
    D.natDegree = 0 := by
  by_contra! nz
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root D (by
    intro h
    exact nz (natDegree_eq_zero_iff_degree_le_zero.mpr h.le))
  exact regular b hb

/-- A pole-free reduced denominator and regularity of the j-th principal
tensor at infinity give the global degree budget. -/
theorem global_tensor_budget (N D : Polynomial K) (j inf : ℕ)
    (regular : ∀ b : K, D.eval b ≠ 0)
    (atInfinity : inf+N.natDegree=D.natDegree+2*j) :
    inf+N.natDegree=2*j := by rw [denominator_degree_zero regular,zero_add] at atInfinity; exact atInfinity

theorem finite_and_infinite_cost (N D : Polynomial K) (b : K) (j inf : ℕ) (hj : j ≠ 0)
    (regular : ∀ a : K, D.eval a ≠ 0) (atInfinity : inf+N.natDegree=D.natDegree+2*j)
    (cost : (j ≤ N.rootMultiplicity b ∧ 10*j ≤ 9*inf) ∨ (10*j ≤ 9*N.rootMultiplicity b ∧ j ≤ inf)) : False := by
  have budget := global_tensor_budget N D j inf regular atInfinity
  have bound : N.rootMultiplicity b ≤ N.natDegree := by
    have h := translated_roots_bound N {b} (N.rootMultiplicity b) (by simp)
    simpa using h
  omega

end
end CubicDescentBounds
