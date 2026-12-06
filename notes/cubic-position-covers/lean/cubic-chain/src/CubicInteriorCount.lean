import CubicCoveredTriples
import CubicRamifiedValueCount
import Mathlib.Data.Finset.Option

namespace CubicComponentBalance.Chart.SourceGerm
open CubicRamification Polynomial Classical
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- For an actual cubic, the budget bounds the number of ramified interior
source points. Their target values are automatically distinct. -/
theorem covered_cubic_interior_count {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h)) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    max v.num.natDegree v.denom.natDegree = 3 →
    (∀ b : K, ∃ a : K, a ≠ 0 ∧ D.eval a ≠ 0 ∧ N.eval a / D.eval a=b) →
    (∃ a : K, a ≠ 0 ∧ D.eval a=0) →
    ∀ S : Finset K, (∀ a ∈ S, a ≠ 0 ∧ (fibreIndex N D a=2 ∨ fibreIndex N D a=3)) →
    S.card ≤ 2 ∧ (∀ a ∈ S, fibreIndex N D a = 3 → S.card ≤ 1) := by
  classical
  intro v ι N D deg covered infinity S branch
  have pos : 0 < max v.num.natDegree v.denom.natDegree := by omega
  have degree : max N.natDegree D.natDegree = 3 := by
    simpa only [N,D,natDegree_map_eq_of_injective ι.injective] using deg
  have ram {a : K} (ha : a ∈ S) : 2 ≤ fibreIndex N D a := by rcases (branch a ha).2 with h|h <;> omega
  let T := S.image (fibreValue N D)
  have card : T.card = S.card := Finset.card_image_of_injOn (by
    intro a ha b hb eqn
    by_contra ne
    exact cubic_branch_values_distinct N D ne degree.le (ram ha) (ram hb) eqn)
  have points (b : K) (hb : b ∈ T.eraseNone) : ∃ a : K, a ≠ 0 ∧ fibreValue N D a = some b ∧
      (fibreIndex N D a = 2 ∨ fibreIndex N D a = 3) := by
    obtain ⟨a,ha,eqn⟩ := Finset.mem_image.mp (Finset.mem_eraseNone.mp hb)
    exact ⟨a,(branch a ha).1,eqn,(branch a ha).2⟩
  obtain ⟨finite,withPole⟩ := ramified_value_count hr u h hn P Q unit p q pos covered infinity T.eraseNone points
  constructor
  · by_cases pole : none ∈ T
    · obtain ⟨a,ha,atPole⟩ := Finset.mem_image.mp pole
      have zero : D.eval a=0 := by by_contra ne; simp [fibreValue,ne] at atPole
      have cost := withPole ⟨a,(branch a ha).1,zero,(branch a ha).2⟩
      rw [Finset.card_eraseNone_of_mem pole,card] at cost
      omega
    · rw [Finset.card_eraseNone_of_not_mem pole,card] at finite
      exact finite
  · intro a ha triple
    by_contra! large
    obtain ⟨b,hb,diff⟩ : ∃ b ∈ S, b ≠ a := by
      obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp large
      by_cases eq : x=a
      · exact ⟨y,hy,eq ▸ ne.symm⟩
      · exact ⟨x,hx,eq⟩
    have vals := cubic_branch_values_distinct N D diff degree.le (ram hb) (ram ha)
    exact distinct_ramified_fibres_exclude_pair hr u h hn P Q unit p q pos covered infinity b a
      (branch b hb).1 (branch a ha).1 vals (branch b hb).2 triple

end
end CubicComponentBalance.Chart.SourceGerm
