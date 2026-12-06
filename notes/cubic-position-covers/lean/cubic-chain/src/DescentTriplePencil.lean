import DescentTripleTarget

namespace CubicDescentAssembly
open Polynomial IntermediateField CubicRamification
noncomputable section
variable {k K : Type*} [Field k] [Field K] [CharZero k] [CharZero K]

private theorem mobius_span (a b c d : k) (det : a*d-b*c ≠ 0) (Z : RatFunc k)
    (dn : RatFunc.C c*Z+RatFunc.C d ≠ 0) (v : RatFunc k)
    (eqn : v=(RatFunc.C a*Z+RatFunc.C b)/(RatFunc.C c*Z+RatFunc.C d)) :
    positionSpan v = positionSpan Z := by
  let S := positionSpan v
  let T := positionSpan Z
  have vz : v ∈ S := IntermediateField.subset_adjoin k _ (Set.mem_singleton v)
  have zz : Z ∈ T := IntermediateField.subset_adjoin k _ (Set.mem_singleton Z)
  have cross := (eq_div_iff dn).mp eqn
  have nz : RatFunc.C (a*d-b*c) ≠ 0 := (map_ne_zero_iff _ RatFunc.C_injective).mpr det
  rw [map_sub,map_mul,map_mul] at nz
  have invdn : RatFunc.C a - RatFunc.C c*v ≠ 0 := by
    intro bad
    apply nz
    linear_combination (RatFunc.C c*Z+RatFunc.C d)*bad + RatFunc.C c*cross
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · rw [eqn]
    exact T.div_mem (T.add_mem (T.mul_mem (T.algebraMap_mem _) zz) (T.algebraMap_mem _))
      (T.add_mem (T.mul_mem (T.algebraMap_mem _) zz) (T.algebraMap_mem _))
  · have inverse : Z=(v*RatFunc.C d-RatFunc.C b)/(RatFunc.C a-RatFunc.C c*v) := by
      apply (eq_div_iff invdn).mpr
      linear_combination -cross
    rw [inverse]
    exact S.div_mem (S.sub_mem (S.mul_mem vz (S.algebraMap_mem _)) (S.algebraMap_mem _))
      (S.sub_mem (S.algebraMap_mem _) (S.mul_mem (S.algebraMap_mem _) vz))

/-- At a triple infinity the actual numerator and denominator are independent
affine functions of one cubic polynomial over k. This retains the entire
fibre pencil through specialization, including poles. -/
theorem triple_infinity_pencil (v : RatFunc k)
    (deg : max v.num.natDegree v.denom.natDegree=3)
    (inf : infinityIndex v.num v.denom=3) :
    ∃ (P : Polynomial k) (a b c d : k), P.natDegree=3 ∧ a*d-b*c ≠ 0 ∧
      v.num=C a*P+C b ∧ v.denom=C c*P+C d := by
  have nc (b : k) : v.num-C b*v.denom ≠ 0 := by
    intro hz
    have eqn := sub_eq_zero.mp hz
    have cd := natDegree_eq_zero_of_isUnit (v.isCoprime_num_denom.symm.isUnit_of_dvd
      ⟨C b,eqn.trans (mul_comm _ _)⟩)
    have low := natDegree_C_mul_le b v.denom
    rw [← eqn,cd] at low
    omega
  have shifted (b : k) (dd : v.denom.natDegree=3) (small : (v.num-C b*v.denom).natDegree=0) :
      ∃ (P : Polynomial k) (a u c d : k), P.natDegree=3 ∧ a*d-u*c ≠ 0 ∧
        v.num=C a*P+C u ∧ v.denom=C c*P+C d := by
    have e := eq_C_of_natDegree_eq_zero small
    have un : (v.num-C b*v.denom).coeff 0 ≠ 0 := fun z => nc b (e.trans (by simp [z]))
    refine ⟨v.denom,b,(v.num-C b*v.denom).coeff 0,1,0,dd,by simpa only [mul_zero,mul_one,zero_sub,neg_ne_zero] using un,?_,by simp⟩
    exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)
  unfold infinityIndex at inf
  split at inf
  · exact shifted 0 (by omega) (by simp; omega)
  · split at inf
    · have e := eq_C_of_natDegree_eq_zero (show v.denom.natDegree=0 by omega)
      have nz : v.denom.coeff 0 ≠ 0 := fun z => v.denom_ne_zero (e.trans (by simp [z]))
      exact ⟨v.num,1,0,0,_,by omega,by simpa using nz,by simp,by simpa using e⟩
    · exact shifted (v.num.leadingCoeff / v.denom.leadingCoeff) (by omega) (by omega)

private theorem normalize_triple_fibre (P : Polynomial K) (a b z : K)
    (tr : (C a*P+C b).rootMultiplicity z=3) :
    ∃ t : K, (P-C t).rootMultiplicity z=3 := by
  have an : a ≠ 0 := by rintro rfl; simp at tr
  refine ⟨-b/a,?_⟩
  have fac : C a*P+C b = C a*(P-C (-b/a)) := by
    rw [mul_sub,← map_mul,show a*(-b/a) = -b by field_simp,map_neg,sub_neg_eq_add]
  rw [fac] at tr
  have nz : C a*(P-C (-b/a)) ≠ 0 := by intro zero; simp [zero] at tr
  simpa only [rootMultiplicity_mul nz,rootMultiplicity_C,zero_add] using tr

/-- A geometric triple in any member of the *original* projective fibre
pencil supplies a translated cube over the base field. -/
theorem actual_pencil_triple_target (ι : k →+* K) (v : RatFunc k)
    (deg : max v.num.natDegree v.denom.natDegree=3) (inf : infinityIndex v.num v.denom=3)
    (p q z : K) (triple : (C p*v.num.map ι+C q*v.denom.map ι).rootMultiplicity z=3) :
    ∃ s : k, ι s=z ∧ positionSpan v = positionSpan ((RatFunc.X-RatFunc.C s)^3) := by
  obtain ⟨P,a,b,c,d,pdeg,det,num,den⟩ := triple_infinity_pencil v deg inf
  let A := algebraMap (Polynomial k) (RatFunc k)
  have n : A v.num=RatFunc.C a*A P+RatFunc.C b := by
    rw [num,map_add,map_mul]; rfl
  have e : A v.denom=RatFunc.C c*A P+RatFunc.C d := by
    rw [den,map_add,map_mul]; rfl
  have dn : A v.denom ≠ 0 := (map_ne_zero_iff A (RatFunc.algebraMap_injective k)).mpr v.denom_ne_zero
  have fields := mobius_span a b c d det (A P) (e ▸ dn) v (by
    conv_lhs => rw [← RatFunc.num_div_denom v]
    exact congrArg₂ (fun x y : RatFunc k => x/y) n e)
  have transformed : C p*v.num.map ι+C q*v.denom.map ι =
      C (p*ι a+q*ι c)*P.map ι+C (p*ι b+q*ι d) := by
    rw [num,den]
    simp only [Polynomial.map_add,Polynomial.map_mul,map_C,map_add,map_mul]
    ring
  rw [transformed] at triple
  obtain ⟨t,et⟩ := normalize_triple_fibre _ _ _ _ triple
  obtain ⟨s,sz,eqn⟩ := triple_polynomial_target_field ι P pdeg z t et
  exact ⟨s,sz,fields.trans eqn⟩

#print axioms triple_infinity_pencil
#print axioms actual_pencil_triple_target
end
end CubicDescentAssembly
