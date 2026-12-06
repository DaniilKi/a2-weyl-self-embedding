import CubicInteriorCount

namespace CubicComponentBalance.Chart.SourceGerm
open CubicRamification Polynomial Classical
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- For an arbitrary cubic whose fibres all meet the chart, a regular unit
pair forces both omitted source points to have ramification index two. -/
theorem covered_cubic_requires_two_double_marks {r : K} (hr : Transcendental ℚ r)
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
    fibreIndex N D 0=2 ∧ infinityIndex N D=2 := by
  classical
  intro v ι N D deg covered infinity
  have count := covered_cubic_interior_count hr u h hn P Q unit p q deg covered infinity
  have degree : max N.natDegree D.natDegree = 3 := by
    simpa only [N,D,natDegree_map_eq_of_injective ι.injective] using deg
  have dn : D ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr v.denom_ne_zero
  have cop : IsCoprime N D := v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)
  have nc (b : K) : N-C b*D ≠ 0 := by
    intro hz
    have eqn := sub_eq_zero.mp hz
    have cd := Polynomial.natDegree_eq_zero_of_isUnit (cop.symm.isUnit_of_dvd ⟨C b,eqn.trans (mul_comm _ _)⟩)
    have low := Polynomial.natDegree_C_mul_le b D
    rw [← eqn,cd] at low
    omega
  obtain ⟨z3,i3⟩ := covered_cubic_omitted_indices N D dn nc degree covered infinity
  let roots := (branchPolynomial N D).roots.toFinset
  let A := roots.filter (fun a => fibreIndex N D a=2)
  let B := roots.filter (fun a => fibreIndex N D a=3)
  let I := A.erase 0
  have ai {a : K} (ha : a ∈ I) : a ≠ 0 ∧ fibreIndex N D a=2 := by
    obtain ⟨nz,h⟩ := Finset.mem_erase.mp ha
    exact ⟨nz,(Finset.mem_filter.mp h).2⟩
  have bi {a : K} (ha : a ∈ B) : a ≠ 0 ∧ fibreIndex N D a=3 := by
    have eq := (Finset.mem_filter.mp ha).2
    exact ⟨fun z => z3 (z ▸ eq),eq⟩
  have ci := (count I (fun a ha => ⟨(ai ha).1,Or.inl (ai ha).2⟩)).1
  have ac : A.card ≤ I.card + (if fibreIndex N D 0=2 then 1 else 0) := by
    by_cases h : 0 ∈ A
    · rw [ite_eq_left (Finset.mem_filter.mp h).2,Finset.card_erase_add_one h]
    · simp only [I,Finset.erase_eq_of_notMem h]
      omega
  have prof := (embedded_cubic_branch_profiles hr u deg).1
  let m := A.card + (if infinityIndex N D=2 then 1 else 0)
  let n := B.card + (if infinityIndex N D=3 then 1 else 0)
  change ((m=4 ∧ n=0) ∨ (m=2 ∧ n=1) ∨ (m=0 ∧ n=2)) at prof
  have profiles : (m=4 ∧ B.card=0) ∨ (m=2 ∧ B.card=1) ∨ (m=0 ∧ B.card=2) := by
    simpa only [n,i3,ite_false,add_zero] using prof
  by_cases has : B.Nonempty
  · obtain ⟨b,hb⟩ := has
    have bc := (count B (fun a ha => ⟨(bi ha).1,Or.inr (bi ha).2⟩)).2 b hb (bi hb).2
    have bn := Finset.card_pos.mpr (show B.Nonempty from ⟨b,hb⟩)
    have empty : I = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have neq : b ≠ a := by intro eq; subst a; have := (ai ha).2; have := (bi hb).2; omega
      have inc (x : K) (hx : x ∈ ({b,a}:Finset K)) :
          x ≠ 0 ∧ (fibreIndex N D x=2 ∨ fibreIndex N D x=3) := by
        rcases Finset.mem_insert.mp hx with rfl|h
        · exact ⟨(bi hb).1,Or.inr (bi hb).2⟩
        · obtain rfl := Finset.mem_singleton.mp h
          exact ⟨(ai ha).1,Or.inl (ai ha).2⟩
      have cap := (count {b,a} inc).2 b (by simp) (bi hb).2
      simpa [neq] using cap
    rw [empty,Finset.card_empty,zero_add] at ac
    unfold m at profiles
    split at ac <;> split at profiles <;> omega
  · have empty := Finset.not_nonempty_iff_eq_empty.mp has
    rw [empty,Finset.card_empty] at profiles
    unfold m at profiles
    split at ac <;> split at profiles <;> omega
end
end CubicComponentBalance.Chart.SourceGerm
