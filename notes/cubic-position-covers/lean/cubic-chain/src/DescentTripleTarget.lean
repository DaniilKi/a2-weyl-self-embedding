import CubicPolynomialForm
import CubicTripleCentre
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace CubicDescentAssembly
open Polynomial IntermediateField CubicRamification
noncomputable section
variable {k : Type*} [Field k] [CharZero k]

abbrev positionSpan (v : RatFunc k) := IntermediateField.adjoin k ({v} : Set (RatFunc k))

private theorem generator_mem (v : RatFunc k) : v ∈ positionSpan v :=
  IntermediateField.subset_adjoin k _ (Set.mem_singleton v)

private theorem span_reciprocal_shift (b : k) (v : RatFunc k) :
    positionSpan (RatFunc.C b + v⁻¹) = positionSpan v := by
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · exact (positionSpan v).add_mem ((positionSpan v).algebraMap_mem b)
      ((positionSpan v).inv_mem (generator_mem v))
  · let S := positionSpan (RatFunc.C b + v⁻¹)
    have h := S.sub_mem (generator_mem (RatFunc.C b + v⁻¹)) (S.algebraMap_mem b)
    change RatFunc.C b + v⁻¹ - RatFunc.C b ∈ S at h
    rw [add_sub_cancel_left] at h
    simpa only [inv_inv] using S.inv_mem h

/-- A triple source infinity supplies a degree-three polynomial generator
of the *same* embedded target position field, over the original constants. -/
theorem triple_infinity_target_field (v : RatFunc k)
    (degree : max v.num.natDegree v.denom.natDegree = 3)
    (inf : infinityIndex v.num v.denom = 3) :
    ∃ P : Polynomial k, P.natDegree=3 ∧
      positionSpan v = positionSpan (algebraMap (Polynomial k) (RatFunc k) P) := by
  obtain ⟨P,d,h | ⟨b,h⟩⟩ := triple_infinity_polynomial_form v degree inf
  · exact ⟨P,d,congrArg positionSpan h⟩
  · exact ⟨P,d,(congrArg positionSpan h).trans (span_reciprocal_shift b _)⟩

/-- A finite geometric triple fibre of that polynomial gives the translated
cube generator over k. No geometric extension remains in the output field. -/
theorem triple_polynomial_target_field {K : Type*} [Field K] [CharZero K]
    (ι : k →+* K) (P : Polynomial k) (degree : P.natDegree=3) (a b : K)
    (triple : (P.map ι - C b).rootMultiplicity a=3) :
    ∃ s : k, ι s=a ∧ positionSpan (algebraMap (Polynomial k) (RatFunc k) P) =
      positionSpan ((RatFunc.X - RatFunc.C s)^3) := by
  obtain ⟨atRoot,shape⟩ := polynomial_triple_descends ι P degree a b triple
  let s := -P.coeff 2/(3*P.leadingCoeff)
  let A := algebraMap (Polynomial k) (RatFunc k)
  let Z := (RatFunc.X - RatFunc.C s)^3
  have top : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun hz => by simp [hz] at degree)
  have nz : RatFunc.C P.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ RatFunc.C_injective).mpr top
  have image : A P = RatFunc.C P.leadingCoeff * Z + RatFunc.C (P.eval s) := by
    have eqn := congrArg A shape
    simpa only [A,Z,s,map_add,map_mul,map_pow,map_sub,RatFunc.algebraMap_C,RatFunc.algebraMap_X] using eqn
  refine ⟨s,atRoot,le_antisymm (adjoin_simple_le_iff.mpr ?_) (adjoin_simple_le_iff.mpr ?_)⟩
  · rw [image]
    exact (positionSpan Z).add_mem ((positionSpan Z).mul_mem ((positionSpan Z).algebraMap_mem _)
      (generator_mem Z)) ((positionSpan Z).algebraMap_mem _)
  · let S := positionSpan (A P)
    have h := S.div_mem (S.sub_mem (generator_mem (A P)) (S.algebraMap_mem (P.eval s)))
      (S.algebraMap_mem P.leadingCoeff)
    change (A P-RatFunc.C (P.eval s))/RatFunc.C P.leadingCoeff ∈ S at h
    rw [image,add_sub_cancel_right,mul_div_cancel_left₀ _ nz] at h
    exact h

#print axioms triple_infinity_target_field
#print axioms triple_polynomial_target_field
end
end CubicDescentAssembly
