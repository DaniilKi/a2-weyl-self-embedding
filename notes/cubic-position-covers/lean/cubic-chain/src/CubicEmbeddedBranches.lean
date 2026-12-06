import CubicBranchProfile
import CubicBranchValues

namespace CubicComponentBalance.Chart.SourceGerm
open CubicRamification Polynomial Classical
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Classification for the original embedded position, after geometric
specialization. Finite positions use actual fibre multiplicities and infinity
uses the degree gap in the fibre through infinity. -/
theorem embedded_cubic_branch_profiles {r : K} (hr : Transcendental ℚ r) (u : positionField)
    (deg : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree = 3) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    let roots := (branchPolynomial N D).roots
    let doubles := (roots.toFinset.filter (fun a => fibreIndex N D a = 2)).card +
      (if infinityIndex N D = 2 then 1 else 0)
    let triples := (roots.toFinset.filter (fun a => fibreIndex N D a = 3)).card +
      (if infinityIndex N D = 3 then 1 else 0)
    ((doubles=4 ∧ triples=0) ∨ (doubles=2 ∧ triples=1) ∨ (doubles=0 ∧ triples=2)) ∧
      (∀ s t : K, s ≠ t → 2 ≤ fibreIndex N D s → 2 ≤ fibreIndex N D t →
        fibreValue N D s ≠ fibreValue N D t) := by
  intro v ι N D roots doubles triples
  have degree : max N.natDegree D.natDegree = 3 := by
    simpa only [N,D,natDegree_map_eq_of_injective ι.injective] using deg
  have dn : D ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr v.denom_ne_zero
  have cop : IsCoprime N D := v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)
  have red (a : K) (pole : D.eval a = 0) : N.eval a ≠ 0 := by
    intro zero
    obtain ⟨f,g,id⟩ := cop
    have h := congrArg (Polynomial.eval a) id
    simp [pole,zero] at h
  have nc (b : K) : N-C b*D ≠ 0 := by
    intro hz
    have eqn := sub_eq_zero.mp hz
    have constant := Polynomial.natDegree_eq_zero_of_isUnit (cop.symm.isUnit_of_dvd ⟨C b,eqn.trans (mul_comm _ _)⟩)
    have low := Polynomial.natDegree_C_mul_le b D
    rw [← eqn,constant] at low
    omega
  exact ⟨cubic_branch_profiles N D dn nc red degree,fun _ _ diff => cubic_branch_values_distinct N D diff degree.le⟩

end
end CubicComponentBalance.Chart.SourceGerm
