import CubicCoveredEndpoints
import CubicDistinctFibres

namespace CubicComponentBalance.Chart.SourceGerm
open CubicRamification Polynomial Classical
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- On a chart meeting every fibre, an embedded cubic with no double
ramification cannot support a regular Weyl pair, for any rational twist. -/
theorem covered_cubic_requires_double {r : K} (hr : Transcendental ℚ r)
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
    (∃ a : K, fibreIndex N D a = 2) ∨ infinityIndex N D = 2 := by
  intro v ι N D deg covered atInf
  classical
  by_contra! no
  obtain ⟨noFin,noInf⟩ := no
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
  obtain ⟨zero,inf⟩ := covered_cubic_omitted_indices N D dn nc degree covered atInf
  let roots := (branchPolynomial N D).roots.toFinset
  let triples := roots.filter (fun a => fibreIndex N D a = 3)
  have empty : roots.filter (fun a => fibreIndex N D a = 2) = ∅ := by
    ext a
    simp [noFin a]
  have ⟨profile,different⟩ := embedded_cubic_branch_profiles hr u deg
  let doubles := (roots.filter (fun a => fibreIndex N D a = 2)).card + (if infinityIndex N D = 2 then 1 else 0)
  let total := triples.card + (if infinityIndex N D = 3 then 1 else 0)
  change ((doubles=4 ∧ total=0) ∨ (doubles=2 ∧ total=1) ∨ (doubles=0 ∧ total=2)) at profile
  have card : triples.card = 2 := by
    simpa [doubles,total,empty,noInf,inf] using profile
  obtain ⟨s,hs,t,ht,diff⟩ := Finset.one_lt_card.mp (show 1 < triples.card by omega)
  have si := (Finset.mem_filter.mp hs).2
  have ti := (Finset.mem_filter.mp ht).2
  have sn : s ≠ 0 := fun z => zero (z ▸ si)
  have tn : t ≠ 0 := fun z => zero (z ▸ ti)
  have vals := different s t diff (si ▸ (by decide : 2 ≤ 3)) (ti ▸ (by decide : 2 ≤ 3))
  exact distinct_ramified_fibres_exclude_pair hr u h hn P Q unit p q (deg ▸ (by decide : 0 < 3)) covered atInf
    s t sn tn vals (Or.inr si) ti

end
end CubicComponentBalance.Chart.SourceGerm
