import CubicFibreOrders

namespace CubicComponentBalance.Chart.SourceGerm
open CubicRamification Polynomial Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- When both source marks are double, each cubic fibre has an interior
point of odd index. Thus every fibre lacking a simple interior preimage
has a totally ramified interior point. -/
theorem cubic_odd_preimage (N D : Polynomial K) (dn : D ≠ 0)
    (nc : ∀ b : K, N-C b*D ≠ 0) (red : ∀ a : K, D.eval a=0 → N.eval a ≠ 0)
    (degree : max N.natDegree D.natDegree=3)
    (zero : fibreIndex N D 0=2) (inf : infinityIndex N D=2) (b : Option K) :
    ∃ a : K, a ≠ 0 ∧ fibreValue N D a=b ∧ (fibreIndex N D a=1 ∨ fibreIndex N D a=3) := by
  classical
  let F := pointFactor N D b
  have nz : F ≠ 0 := by cases b with | none => exact dn | some b => exact nc b
  have cap : F.natDegree ≤ 3 := by
    cases b with
    | none => exact (le_max_right _ _).trans degree.le
    | some b => exact (natDegree_sub_le _ _).trans ((max_le_max_left _ (natDegree_C_mul_le _ _)).trans degree.le)
  have finiteDegree : F.natDegree=1 ∨ F.natDegree=3 := by
    by_cases low : F.natDegree < 3
    · have gap := infinity_fibre_order N D dn nc b (degree ▸ low)
      change infinityIndex N D = max N.natDegree D.natDegree-F.natDegree at gap
      rw [degree,inf] at gap
      omega
    · omega
  by_contra missing
  have even (a : K) (ha : a ∈ F.roots.toFinset) : F.roots.count a = 2 := by
    have mem := Multiset.mem_toFinset.mp ha
    have rt := (mem_roots nz).mp mem
    have ⟨value,idx⟩ := finite_fibre_index N D a b (red a) rt
    change fibreIndex N D a = F.rootMultiplicity a at idx
    have pos := (rootMultiplicity_pos nz).mpr rt
    have upper : F.rootMultiplicity a ≤ F.natDegree := by
      simpa using CubicDescentBounds.translated_roots_bound F {a} (F.rootMultiplicity a) (by simp)
    rw [count_roots,← idx]
    by_cases at0 : a=0
    · simpa [at0] using zero
    · by_contra different
      exact missing ⟨a,at0,value,by omega⟩
  have total := Multiset.toFinset_sum_count_eq F.roots
  rw [Finset.sum_congr rfl even,Finset.sum_const,IsAlgClosed.card_roots_eq_natDegree] at total
  change _ * 2 = F.natDegree at total
  omega

end
end CubicComponentBalance.Chart.SourceGerm
