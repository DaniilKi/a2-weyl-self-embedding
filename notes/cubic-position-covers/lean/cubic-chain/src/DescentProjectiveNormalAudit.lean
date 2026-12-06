import DescentProjectiveNormal

namespace CubicDescentAssembly.ProjectiveShift
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- The physical operators z²∂−λz and −∂ in reciprocal coordinates.
This exercises a nonzero positive shift and its chart reversal at every λ. -/
theorem raising_chart_control (twist : K) :
    MatchedCharts (⟨[(2,1,1),(1,0,-twist)]⟩ : NormalOperator K)
      ⟨[(0,1,-1)]⟩ twist := by
  intro k
  by_cases h : k = 1
  · subst k
    simp [normalRows]
    ring
  · have h' : (-1 : ℤ) ≠ -k := by omega
    simp [normalRows,h',Ne.symm h]

/-- A matching of Laurent coefficients on all nonnegative reciprocal
monomials suffices to recover the polynomial row identity. -/
theorem matchedCharts_of_monomials [CharZero K] (A R : NormalOperator K) (twist : K)
    (identify : ∀ (k : ℤ) (n : ℕ),
      (normalRows R (-k)).eval (n : K) = (normalRows A k).eval (twist-(n : K))) :
    MatchedCharts A R twist := by
  intro k
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
  rintro _ ⟨n,rfl⟩
  simpa [eval_comp] using identify k n

end
end CubicDescentAssembly.ProjectiveShift
#check CubicDescentAssembly.ProjectiveShift.matched_normal_commutator_diagonal_ne_one
#print axioms CubicDescentAssembly.ProjectiveShift.matched_normal_commutator_diagonal_ne_one
#print axioms CubicDescentAssembly.ProjectiveShift.matchedCharts_of_monomials
#print axioms CubicDescentAssembly.ProjectiveShift.raising_chart_control

