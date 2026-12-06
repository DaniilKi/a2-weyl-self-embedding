import CubicProjectiveBranch
import CubicDistinctFibres

namespace CubicRamification
open Polynomial CubicComponentBalance.Chart.SourceGerm Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem local_branch_index (N D : Polynomial K) (a : K) (dn : D ≠ 0)
    (nc : ∀ b : K, N-C b*D ≠ 0) (red : ∀ t : K, D.eval t = 0 → N.eval t ≠ 0) :
    (branchPolynomial N D).rootMultiplicity a = fibreIndex N D a - 1 := by
  by_cases pole : D.eval a = 0
  · rw [fibreIndex,ite_eq_left pole]
    exact pole_branch_order N D a dn pole (red a pole)
  · rw [fibreIndex,ite_eq_right pole]
    exact finite_branch_order N D a _ (nc _) (div_mul_cancel₀ _ pole).symm pole

private theorem fibre_degree_bound (N D : Polynomial K) (a : K)
    (degree : max N.natDegree D.natDegree = 3) : fibreIndex N D a ≤ 3 := by
  have bound (F : Polynomial K) : F.rootMultiplicity a ≤ F.natDegree := by
    simpa using CubicDescentBounds.translated_roots_bound F {a} (F.rootMultiplicity a) (by simp)
  unfold fibreIndex
  split
  · exact (bound D).trans (degree ▸ le_max_right _ _)
  · apply (bound _).trans
    exact (natDegree_sub_le _ _).trans ((max_le_max_left _ (natDegree_C_mul_le _ _)).trans_eq degree)

private theorem split_counts (m : Multiset K) (h : ∀ a, m.count a ≤ 2) :
    (m.toFinset.filter (fun a => m.count a = 1)).card +
      2*(m.toFinset.filter (fun a => m.count a = 2)).card = m.card := by
  rw [← Multiset.toFinset_sum_count_eq]
  calc
    _ = ∑ a ∈ m.toFinset, ((if m.count a = 1 then 1 else 0) + 2*(if m.count a = 2 then 1 else 0)) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,Finset.sum_boole]
      simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      have low := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
      have high := h a
      rcases (show m.count a = 1 ∨ m.count a = 2 by omega) with eq | eq <;> simp [eq]

/-- Possible numbers of geometric double and triple source points, including
infinity, for a reduced rational cubic in characteristic zero. -/
theorem cubic_branch_profiles (N D : Polynomial K) (dn : D ≠ 0)
    (nc : ∀ b : K, N-C b*D ≠ 0) (red : ∀ t : K, D.eval t = 0 → N.eval t ≠ 0)
    (degree : max N.natDegree D.natDegree = 3) :
    let roots := (branchPolynomial N D).roots
    let doubles := (roots.toFinset.filter (fun a => fibreIndex N D a = 2)).card +
      (if infinityIndex N D = 2 then 1 else 0)
    let triples := (roots.toFinset.filter (fun a => fibreIndex N D a = 3)).card +
      (if infinityIndex N D = 3 then 1 else 0)
    (doubles=4 ∧ triples=0) ∨ (doubles=2 ∧ triples=1) ∨ (doubles=0 ∧ triples=2) := by
  intro roots doubles triples
  have counts (a : K) : roots.count a = fibreIndex N D a - 1 :=
    (count_roots _).trans (local_branch_index N D a dn nc red)
  have total := cubic_branch_total N D dn nc degree
  change roots.card + (infinityIndex N D - 1) = 4 at total
  have sc := split_counts roots (fun a => by rw [counts]; have := fibre_degree_bound N D a degree; omega)
  have eqf (e : ℕ) (he : 0 < e) : roots.toFinset.filter (fun a => roots.count a = e) =
      roots.toFinset.filter (fun a => fibreIndex N D a = e+1) := by
    ext a
    simp only [Finset.mem_filter,counts]
    constructor <;> rintro ⟨ha,h⟩ <;> exact ⟨ha,by omega⟩
  rw [eqf 1 (by decide),eqf 2 (by decide)] at sc
  have inf : infinityIndex N D ≤ 3 := by
    have d : D.natDegree ≤ 3 := le_trans (le_max_right _ _) degree.le
    have n : N.natDegree ≤ 3 := le_trans (le_max_left _ _) degree.le
    unfold infinityIndex
    split <;> (try split) <;> omega
  norm_num at sc
  unfold doubles triples
  split <;> split <;> omega

end
end CubicRamification
