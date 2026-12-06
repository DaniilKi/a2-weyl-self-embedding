import CubicDistinctFibres

namespace CubicComponentBalance.Chart.SourceGerm
noncomputable section
open Classical
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- With a regular unit pair and a chart meeting every fibre, at most two
distinct target values can have interior index two or three. Count infinity
once if it is among the specified branch values. -/
theorem ramified_value_count {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h)) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    ∀ deg : 0 < max v.num.natDegree v.denom.natDegree,
    (∀ b : K, ∃ a : K, a ≠ 0 ∧ D.eval a ≠ 0 ∧ N.eval a / D.eval a=b) →
    (∃ a : K, a ≠ 0 ∧ D.eval a=0) →
    ∀ S : Finset K,
      (∀ b ∈ S, ∃ a : K, a ≠ 0 ∧ fibreValue N D a = some b ∧
        (fibreIndex N D a = 2 ∨ fibreIndex N D a = 3)) →
      S.card ≤ 2 ∧
      ((∃ a : K, a ≠ 0 ∧ D.eval a = 0 ∧ (fibreIndex N D a = 2 ∨ fibreIndex N D a = 3)) →
        S.card ≤ 1) := by
  intro v ι N D deg covered infinity S branches
  classical
  obtain ⟨L,row,nz,hj,target,rep⟩ := positive_row_of_unit_pair u h hn P Q unit p q
  obtain ⟨F,_,_,_,bound,cost⟩ := global_principal_budget hr u h hn P Q unit p q L nz row rep target deg covered infinity
  let R := F.num.map ι
  have rd : R.natDegree = F.num.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective F.num
  have point (a : K) (ha : a ≠ 0) (idx : fibreIndex N D a = 2 ∨ fibreIndex N D a = 3) :
      ∃ k, row.natDegree ≤ k ∧
        (D.eval a ≠ 0 → k = R.rootMultiplicity (N.eval a / D.eval a)) ∧
        (D.eval a = 0 → k + F.num.natDegree = 2*row.natDegree) := by
    have prime : Nat.Prime (fibreIndex N D a) := by rcases idx with d|d <;> rw [d] <;> decide
    obtain ⟨k,f,i,d,t⟩ := cost a ha (fibreIndex N D a) prime
      (fun z => ite_eq_left z) (fun n => ite_eq_right n)
    refine ⟨k,?_,f,i⟩
    rcases idx with eq|eq
    · exact d eq
    · have := t eq
      omega
  have root (b : K) (hb : b ∈ S) : row.natDegree ≤ R.rootMultiplicity b := by
    obtain ⟨a,ha,val,idx⟩ := branches b hb
    by_cases pole : D.eval a = 0
    · simp [fibreValue,pole] at val
    · simp only [fibreValue,if_neg pole,Option.some.injEq] at val
      obtain ⟨k,low,fin,_⟩ := point a ha idx
      rw [← val,← fin pole]
      exact low
  have total := CubicDescentBounds.translated_roots_bound R S row.natDegree root
  rw [rd] at total
  constructor
  · by_contra! big
    have := Nat.mul_le_mul_left row.natDegree (show 3 ≤ S.card by omega)
    omega
  · rintro ⟨a,ha,pole,idx⟩
    obtain ⟨k,low,_,inf⟩ := point a ha idx
    have := inf pole
    by_contra! big
    have := Nat.mul_le_mul_left row.natDegree (show 2 ≤ S.card by omega)
    omega

end
end CubicComponentBalance.Chart.SourceGerm
