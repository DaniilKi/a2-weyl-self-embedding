import CubicDistinctFibres

namespace CubicComponentBalance.Chart.SourceGerm
open Polynomial Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem two_double_roots (F : Polynomial K) {s t : K} (diff : s ≠ t)
    (hs : 2 ≤ F.rootMultiplicity s) (ht : 2 ≤ F.rootMultiplicity t) :
    4 ≤ F.natDegree := by
  classical
  have h := CubicDescentBounds.translated_roots_bound F {s,t} 2 (by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact hs
    · exact (Finset.mem_singleton.mp h) ▸ ht)
  simpa [diff] using h

/-- On a cubic two distinct ramified finite source points always have
distinct projective target values, with poles included. -/
theorem cubic_branch_values_distinct (N D : Polynomial K) {s t : K} (diff : s ≠ t)
    (degree : max N.natDegree D.natDegree ≤ 3)
    (hs : 2 ≤ fibreIndex N D s) (ht : 2 ≤ fibreIndex N D t) :
    fibreValue N D s ≠ fibreValue N D t := by
  intro same
  have dn := (le_max_right N.natDegree D.natDegree).trans degree
  by_cases S : D.eval s = 0 <;> by_cases T : D.eval t = 0
  · rw [fibreIndex,ite_eq_left S] at hs
    rw [fibreIndex,ite_eq_left T] at ht
    have := two_double_roots D diff hs ht
    omega
  · simp [fibreValue,S,T] at same
  · simp [fibreValue,S,T] at same
  · simp only [fibreValue,ite_eq_right S,ite_eq_right T,Option.some.injEq] at same
    rw [fibreIndex,ite_eq_right S,same] at hs
    rw [fibreIndex,ite_eq_right T] at ht
    have low := two_double_roots _ diff hs ht
    have high := (natDegree_sub_le N (C (N.eval t / D.eval t)*D)).trans
      ((max_le_max_left _ (natDegree_C_mul_le _ _)).trans degree)
    omega

end
end CubicComponentBalance.Chart.SourceGerm
