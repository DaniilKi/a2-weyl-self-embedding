import CubicCoveredMarks
import CubicOddPreimage

namespace CubicComponentBalance.Chart.SourceGerm
open CubicRamification Polynomial Classical
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- For an arbitrary embedded cubic meeting every target fibre, a global
regular Weyl pair forces all but at most one projective target value to have
a simple interior preimage. -/
theorem covered_cubic_one_exceptional_value {r : K} (hr : Transcendental ℚ r)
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
    ∃ exception : Option K, ∀ b : Option K, b ≠ exception →
      ∃ a : K, a ≠ 0 ∧ fibreValue N D a=b ∧ fibreIndex N D a=1 := by
  classical
  intro v ι N D deg covered infinity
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
  have red (a : K) (pole : D.eval a=0) : N.eval a ≠ 0 := by
    intro zero
    obtain ⟨f,g,id⟩ := cop
    have h := congrArg (eval a) id
    simp [pole,zero] at h
  obtain ⟨zero,inf⟩ := covered_cubic_requires_two_double_marks hr u h hn P Q unit p q deg covered infinity
  have odd := cubic_odd_preimage N D dn nc red degree zero inf
  let simple (b : Option K) := ∃ a : K, a ≠ 0 ∧ fibreValue N D a=b ∧ fibreIndex N D a=1
  by_cases all : ∀ b, simple b
  · exact ⟨none, fun b _ => all b⟩
  obtain ⟨b,bad⟩ := Classical.not_forall.mp all
  obtain ⟨t,tn,tv,ts|tt⟩ := odd b
  · exact (bad ⟨t,tn,tv,ts⟩).elim
  refine ⟨b,?_⟩
  intro c diff
  obtain ⟨s,sn,sv,ss|st⟩ := odd c
  · exact ⟨s,sn,sv,ss⟩
  · exact (distinct_ramified_fibres_exclude_pair hr u h hn P Q unit p q
      (deg ▸ (by decide : 0 < 3)) covered infinity s t sn tn (fun eqn => diff (sv.symm.trans (eqn.trans tv)))
      (Or.inr st) tt).elim

end
end CubicComponentBalance.Chart.SourceGerm
