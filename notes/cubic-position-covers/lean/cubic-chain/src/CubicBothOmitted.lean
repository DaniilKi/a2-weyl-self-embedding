import CubicBothTripleFibres

namespace CubicComponentBalance.Chart
open Polynomial Classical SourceGerm CubicRamification
noncomputable section
attribute [-instance] positionFieldComm

private theorem normalized_fibre_mem (v : SourceLine) (b : Option BaseLine) :
    let A := algebraMap (Polynomial BaseLine) SourceLine
    let S := IntermediateField.adjoin BaseLine ({v} : Set SourceLine)
    A (pointFactor v.num v.denom b) / A v.denom ∈ S := by
  intro A S
  have dn : A v.denom ≠ 0 := (map_ne_zero_iff A (RatFunc.algebraMap_injective BaseLine)).mpr v.denom_ne_zero
  cases b with
  | none => simpa [pointFactor,div_self dn] using S.one_mem
  | some b =>
    change A (v.num - C b*v.denom) / A v.denom ∈ S
    rw [map_sub,map_mul,sub_div,mul_div_cancel_right₀ _ dn]
    change algebraMap _ _ v.num / algebraMap _ _ v.denom - RatFunc.C b ∈ S
    rw [RatFunc.num_div_denom]
    exact S.sub_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) (S.algebraMap_mem b)

theorem both_endpoint_cube_mem (v : SourceLine) (deg : max v.num.natDegree v.denom.natDegree = 3)
    (zero : fibreIndex v.num v.denom 0 = 3) (inf : infinityIndex v.num v.denom = 3) :
    RatFunc.X^3 ∈ IntermediateField.adjoin BaseLine ({v} : Set SourceLine) := by
  let S := IntermediateField.adjoin BaseLine ({v} : Set SourceLine)
  let A := algebraMap (Polynomial BaseLine) SourceLine
  have nc (b : BaseLine) : v.num-C b*v.denom ≠ 0 := by
    intro hz
    have eqn := sub_eq_zero.mp hz
    have cd := natDegree_eq_zero_of_isUnit (v.isCoprime_num_denom.symm.isUnit_of_dvd ⟨C b,eqn.trans (mul_comm _ _)⟩)
    have low := natDegree_C_mul_le b v.denom
    rw [← eqn,cd] at low
    omega
  obtain ⟨⟨b,c,cn,first⟩,⟨e,f,fn,last⟩⟩ := omitted_triple_fibres _ _ v.denom_ne_zero nc deg zero inf
  have m := S.div_mem (normalized_fibre_mem v b) (normalized_fibre_mem v e)
  change (A (pointFactor _ _ b) / A v.denom) / (A (pointFactor _ _ e) / A v.denom) ∈ S at m
  have dn : A v.denom ≠ 0 := (map_ne_zero_iff A (RatFunc.algebraMap_injective BaseLine)).mpr v.denom_ne_zero
  rw [first,last,div_div_div_cancel_right₀ dn,map_mul,map_pow] at m
  change RatFunc.C c * RatFunc.X^3 / RatFunc.C f ∈ S at m
  have h := S.div_mem (S.mul_mem m (S.algebraMap_mem f)) (S.algebraMap_mem c)
  change (RatFunc.C c * RatFunc.X^3 / RatFunc.C f * RatFunc.C f) / RatFunc.C c ∈ S at h
  rwa [div_mul_cancel₀ _ ((map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr fn),mul_div_cancel_left₀ _ ((map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr cn)] at h

/-- If both omitted source points are triple, the actual embedded target
contains the source cube. Component balance excludes regular generation,
for every second generator in the ambient division ring. -/
theorem both_omitted_triples_no_regeneration (u : positionField) (V : Ambient) (P Q : longitudinal)
    (unit : Q*P-P*Q=1) (deg : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (zero : fibreIndex (positionLineEquiv u).num (positionLineEquiv u).denom 0=3)
    (inf : infinityIndex (positionLineEquiv u).num (positionLineEquiv u).denom=3) :
    generatedOverParameter u V ≠ generatedOverParameter (embedChart P) (embedChart Q) := by
  intro eqn
  have inside : embedLine (RatFunc.X^3) ∈ targetPositions u := by
    rw [← target_line_image]
    exact ⟨_,both_endpoint_cube_mem _ deg zero inf,rfl⟩
  have xcoord : embedLine RatFunc.X = genericPosition := by
    rw [← line_parameter,← positionLine_coordinate]
    change ((positionLineEquiv.symm (positionLineEquiv _)) : positionField).val = _
    rw [positionLineEquiv.symm_apply_apply,pencil_x]
    rfl
  rw [map_pow,xcoord] at inside
  have inc : targetPositions u ≤ generatedOverParameter u V := by
    apply Subfield.closure_mono
    rintro _ (rfl|rfl) <;> simp
  apply no_position_power_in_regular_pair P Q unit 2
  rw [← eqn]
  simpa [genericPosition] using (generatedOverParameter u V).inv_mem (inc inside)

end
end CubicComponentBalance.Chart
