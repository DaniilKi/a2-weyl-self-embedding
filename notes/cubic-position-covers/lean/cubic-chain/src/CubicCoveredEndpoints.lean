import CubicEmbeddedBranches
import CubicSourceInfinity

namespace CubicComponentBalance.Chart.SourceGerm
open CubicRamification Polynomial Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem triple_root_only (F : Polynomial K) (nz : F ≠ 0) (deg : F.natDegree ≤ 3)
    {s t : K} (triple : F.rootMultiplicity s = 3) (root : F.IsRoot t) : s=t := by
  classical
  have c : F.roots.count s = 3 := (count_roots F).trans triple
  have top : F.roots.count s = F.roots.card := by
    have le := Multiset.count_le_card s F.roots
    have cap := F.card_roots'
    omega
  exact Multiset.count_eq_card.mp top t ((mem_roots nz).mpr root)

/-- Coverage of every fibre by the open chart prevents either omitted
source point (zero and infinity) from being totally ramified. -/
theorem covered_cubic_omitted_indices (N D : Polynomial K) (dn : D ≠ 0)
    (nc : ∀ b : K, N-C b*D ≠ 0) (degree : max N.natDegree D.natDegree = 3)
    (covered : ∀ b : K, ∃ a : K, a ≠ 0 ∧ D.eval a ≠ 0 ∧ N.eval a / D.eval a=b)
    (atInf : ∃ a : K, a ≠ 0 ∧ D.eval a=0) :
    fibreIndex N D 0 ≠ 3 ∧ infinityIndex N D ≠ 3 := by
  have cap : D.natDegree ≤ 3 := (le_max_right _ _).trans degree.le
  have fibre (b : K) : (N-C b*D).natDegree ≤ 3 :=
    (natDegree_sub_le _ _).trans ((max_le_max_left _ (natDegree_C_mul_le _ _)).trans degree.le)
  have root (b : K) : ∃ a : K, a ≠ 0 ∧ (N-C b*D).IsRoot a := by
    obtain ⟨a,ha,da,ba⟩ := covered b
    exact ⟨a,ha,by simpa [IsRoot,sub_eq_zero] using (div_eq_iff da).mp ba⟩
  constructor
  · intro idx
    by_cases d0 : D.eval 0 = 0
    · rw [fibreIndex,ite_eq_left d0] at idx
      obtain ⟨a,ha,rt⟩ := atInf
      exact ha (triple_root_only D dn cap idx rt).symm
    · rw [fibreIndex,ite_eq_right d0] at idx
      obtain ⟨a,ha,rt⟩ := root (N.eval 0 / D.eval 0)
      exact ha (triple_root_only _ (nc _) (fibre _) idx rt).symm
  · have pos (b : K) : 0 < (N-C b*D).natDegree := by
      obtain ⟨a,_,rt⟩ := root b
      exact natDegree_pos_of_aeval_root (z := a) (nc b) (by rw [coe_aeval_eq_eval]; exact rt) (fun _ h => h)
    have dp : 0 < D.natDegree := by
      obtain ⟨a,_,rt⟩ := atInf
      exact natDegree_pos_of_aeval_root (z := a) dn (by rw [coe_aeval_eq_eval]; exact rt) (fun _ h => h)
    have np : 0 < N.natDegree := by simpa using pos 0
    have eqp := pos (N.leadingCoeff / D.leadingCoeff)
    unfold infinityIndex
    split <;> (try split) <;> omega

end
end CubicComponentBalance.Chart.SourceGerm
