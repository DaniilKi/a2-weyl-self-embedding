import DescentCyclicBatch
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace CubicDescentAssembly
open Polynomial CubicRamification
open CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm

/-- Equality to a regular unit pair already implies the nonzero derivative
needed by the operator lemmas. A zero derivative makes the prescribed
momentum zero, so the proposed field is contained in the position field. -/
theorem regenerative_derivative_ne (u h : positionField) (P Q : longitudinal)
    (unit : Q*P-P*Q=1) (regenerates : generatedOverParameter u (twistedMomentum u h)=
      generatedOverParameter (embedChart P) (embedChart Q)) : positionDerivative u ≠ 0 := by
  intro zero
  have inc : generatedOverParameter (embedChart P) (embedChart Q) ≤ positionField := by
    rw [← regenerates]
    apply Subfield.closure_le.mpr
    rintro a (rfl|rfl|rfl)
    · exact Subfield.subset_closure ⟨x*y,rfl⟩
    · exact u.property
    · simpa [twistedMomentum,zero] using positionField.zero_mem
  have p : embedChart P ∈ positionField := inc (Subfield.subset_closure (by simp))
  have q : embedChart Q ∈ positionField := inc (Subfield.subset_closure (by simp))
  have same : Q*P=P*Q := embedChart_injective
    ((embedChart.map_mul Q P).trans ((positions_commute q p).eq.trans (embedChart.map_mul P Q).symm))
  exact zero_ne_one ((sub_eq_zero.mpr same).symm.trans unit)

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

open Classical in
/-- Number of geometric source points of a given ramification index among
the projective branch locus. This is the count from the existing classifier. -/
def profileCount (N D : Polynomial K) (e : ℕ) :=
  (((branchPolynomial N D).roots.toFinset).filter (fun a => fibreIndex N D a=e)).card +
    (if infinityIndex N D=e then 1 else 0)

theorem projective_triples_of_count (N D : Polynomial K) (two : profileCount N D 3=2) :
    ∃ a b : Option K, a ≠ b ∧ sourceIndex N D a=3 ∧ sourceIndex N D b=3 := by
  classical
  let S := (branchPolynomial N D).roots.toFinset.filter (fun a => fibreIndex N D a=3)
  change S.card+(if infinityIndex N D=3 then 1 else 0)=2 at two
  have index (s : K) (hs : s ∈ S) : fibreIndex N D s=3 := (Finset.mem_filter.mp hs).2
  by_cases inf : infinityIndex N D=3
  · rw [ite_eq_left inf] at two
    obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact ⟨none,some s,by simp,inf,index s hs⟩
  · rw [ite_eq_right inf] at two
    obtain ⟨a,b,ha,hb,ne⟩ := Finset.one_lt_card_iff.mp (show 1 < S.card by omega)
    exact ⟨some a,some b,fun eqn => ne (Option.some.inj eqn),index a ha,index b hb⟩

/-- Actual regeneration leaves only the two noncyclic branch profiles.
The derivative follows from regeneration and there is no premise choosing
or normalizing the branch points. -/
theorem regenerative_cubic_profiles {r : K} (hr : Transcendental ℚ r) (u h : positionField)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (eqn : generatedOverParameter u (twistedMomentum u h)=
      generatedOverParameter (embedChart P) (embedChart Q)) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    (profileCount N D 2=4 ∧ profileCount N D 3=0) ∨
    (profileCount N D 2=2 ∧ profileCount N D 3=1) := by
  intro v N D
  rcases (embedded_cubic_branch_profiles hr u degree).1 with four|mixed|cyclic
  · exact Or.inl four
  · exact Or.inr mixed
  · obtain ⟨a,b,ne,ha,hb⟩ := projective_triples_of_count N D cyclic.2
    exact (cyclic_cubic_no_regeneration hr u h (regenerative_derivative_ne u h P Q unit eqn)
      P Q unit a b ne degree ha hb eqn).elim

private theorem baseValue_algebraMap {L : Type*} [Field L] [CharZero L] [Algebra BaseLine L]
    (hr : Transcendental ℚ (algebraMap BaseLine L RatFunc.X)) :
    baseValue (algebraMap BaseLine L RatFunc.X) hr=algebraMap BaseLine L := by
  let f := baseValue (algebraMap BaseLine L RatFunc.X) hr
  let g := algebraMap BaseLine L
  apply IsFractionRing.ringHom_ext (A := Polynomial ℚ)
  suffices H : f.comp (algebraMap (Polynomial ℚ) BaseLine)=g.comp (algebraMap (Polynomial ℚ) BaseLine) by
    exact DFunLike.congr_fun H
  apply Polynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun (Subsingleton.elim
      ((f.comp (algebraMap (Polynomial ℚ) BaseLine)).comp C)
      ((g.comp (algebraMap (Polynomial ℚ) BaseLine)).comp C)) a
  · change f (algebraMap (Polynomial ℚ) BaseLine X)=g (algebraMap (Polynomial ℚ) BaseLine X)
    rw [RatFunc.algebraMap_X]
    exact baseValue_X _ _

/-- Fixed-field form over the algebraic closure of the actual ℚ(r), using
the canonical coefficient embedding. -/
theorem geometric_regenerative_cubic_profiles (u h : positionField)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (eqn : generatedOverParameter u (twistedMomentum u h)=
      generatedOverParameter (embedChart P) (embedChart Q)) :
    let v := positionLineEquiv u
    let g := algebraMap BaseLine (AlgebraicClosure BaseLine)
    let N := v.num.map g
    let D := v.denom.map g
    (profileCount N D 2=4 ∧ profileCount N D 3=0) ∨
    (profileCount N D 2=2 ∧ profileCount N D 3=1) := by
  intro v g N D
  let f := (aeval (R := ℚ) (g RatFunc.X)).toRingHom
  let j := g.comp (algebraMap (Polynomial ℚ) BaseLine)
  have maps : f=j := by
    apply Polynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (Subsingleton.elim (f.comp C) (j.comp C)) a
    · simp [f,j,RatFunc.algebraMap_X]
  have hr : Transcendental ℚ (g RatFunc.X) := by
    apply transcendental_iff_injective.mpr
    change Function.Injective f
    rw [maps]
    exact g.injective.comp (RatFunc.algebraMap_injective ℚ)
  have out := regenerative_cubic_profiles hr u h P Q unit degree eqn
  dsimp only at out
  have agree : baseValue (g RatFunc.X) hr=g := baseValue_algebraMap hr
  rw [agree] at out
  exact out

#print axioms regenerative_derivative_ne
#print axioms projective_triples_of_count
#print axioms regenerative_cubic_profiles
#print axioms geometric_regenerative_cubic_profiles
end
end CubicDescentAssembly
