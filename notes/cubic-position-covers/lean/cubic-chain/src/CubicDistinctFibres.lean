import CubicGlobalPrincipalBudget
import CubicPositiveRow

namespace CubicComponentBalance.Chart.SourceGerm
noncomputable section
open Classical
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- The geometric fibre value, retaining infinity as a separate point. -/
def fibreValue (N D : Polynomial K) (a : K) : Option K :=
  if D.eval a = 0 then none else some (N.eval a / D.eval a)

/-- The multiplicity in the finite or reciprocal target coordinate. -/
def fibreIndex (N D : Polynomial K) (a : K) : ℕ :=
  if D.eval a = 0 then D.rootMultiplicity a
  else (N - Polynomial.C (N.eval a / D.eval a) * D).rootMultiplicity a

/-- When every fibre meets the chart, a triple point and a second double
or triple point at a different target value exclude any regular Weyl pair.
Either branch value may be infinity. -/
theorem distinct_ramified_fibres_exclude_pair {r : K} (hr : Transcendental ℚ r)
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
    ∀ s t : K, s ≠ 0 → t ≠ 0 → fibreValue N D s ≠ fibreValue N D t →
    (fibreIndex N D s = 2 ∨ fibreIndex N D s = 3) → fibreIndex N D t = 3 → False := by
  intro v ι N D deg covered infinity s t sn tn distinct ds tt
  obtain ⟨L,row,nz,hj,target,rep⟩ := positive_row_of_unit_pair u h hn P Q unit p q
  obtain ⟨F,_,_,_,bound,cost⟩ := global_principal_budget hr u h hn P Q unit p q L nz row rep target deg covered infinity
  have point (a : K) (ha : a ≠ 0) (prime : Nat.Prime (fibreIndex N D a)) :=
    cost a ha (fibreIndex N D a) prime (fun z => ite_eq_left z) (fun n => ite_eq_right n)
  have ps : Nat.Prime (fibreIndex N D s) := by rcases ds with h | h <;> rw [h] <;> decide
  have pt : Nat.Prime (fibreIndex N D t) := by rw [tt]; decide
  obtain ⟨i,si,sp,s2,s3⟩ := point s sn ps
  obtain ⟨k,ti,tp,_,t3⟩ := point t tn pt
  have sc : row.natDegree ≤ i := by rcases ds with d|d; exact s2 d; have := s3 d; omega
  have tc := t3 tt
  let R := F.num.map ι
  have rd : R.natDegree = F.num.natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective F.num
  have rb (b : K) : R.rootMultiplicity b ≤ R.natDegree := by
    simpa using CubicDescentBounds.translated_roots_bound R {b} (R.rootMultiplicity b) (by simp)
  by_cases S : D.eval s = 0
  · by_cases T : D.eval t = 0
    · exact distinct (by simp [fibreValue,S,T])
    · have eqs := sp S
      have eqt := ti T
      have := rb (N.eval t / D.eval t)
      change k = R.rootMultiplicity (N.eval t / D.eval t) at eqt
      omega
  · by_cases T : D.eval t = 0
    · have eqs := si S
      have eqt := tp T
      have := rb (N.eval s / D.eval s)
      change i = R.rootMultiplicity (N.eval s / D.eval s) at eqs
      omega
    · have different : N.eval s / D.eval s ≠ N.eval t / D.eval t := by
        intro same
        exact distinct (by simp [fibreValue,S,T,same])
      exact CubicDescentBounds.two_irregular_points R _ _ different row.natDegree hj
        (rd.trans_le bound) ((si S) ▸ sc) ((ti T) ▸ tc)

end
end CubicComponentBalance.Chart.SourceGerm
