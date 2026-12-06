import CubicProjectiveBranch
import Mathlib.FieldTheory.RatFunc.AsPolynomial

namespace CubicRamification
open Polynomial
noncomputable section
variable {k : Type*} [Field k] [CharZero k]

private theorem constant_fibre_normal_form (v : RatFunc k) (b c : k) (cn : c ≠ 0)
    (deg : v.denom.natDegree = 3) (eqn : v.num-C b*v.denom = C c) :
    ∃ P : Polynomial k, P.natDegree=3 ∧
      v = RatFunc.C b + (algebraMap (Polynomial k) (RatFunc k) P)⁻¹ := by
  let A := algebraMap (Polynomial k) (RatFunc k)
  refine ⟨C c⁻¹*v.denom,by rw [natDegree_C_mul (inv_ne_zero cn),deg],?_⟩
  have h := congrArg A (sub_eq_iff_eq_add.mp eqn)
  have dn : A v.denom ≠ 0 := (map_ne_zero_iff A (RatFunc.algebraMap_injective k)).mpr v.denom_ne_zero
  have scalar : RatFunc.C c ≠ 0 := (map_ne_zero_iff _ RatFunc.C_injective).mpr cn
  conv_lhs => rw [← RatFunc.num_div_denom v]
  change A v.num / A v.denom = RatFunc.C b + (A (C c⁻¹*v.denom))⁻¹
  rw [map_add,map_mul] at h
  rw [h,map_mul]
  change (RatFunc.C c + RatFunc.C b * A v.denom) / A v.denom =
    RatFunc.C b + (RatFunc.C c⁻¹*A v.denom)⁻¹
  rw [map_inv₀]
  field_simp
  exact add_comm _ _

/-- A totally ramified rational source infinity puts the cubic in polynomial
form by a target change over the original coefficient field. -/
theorem triple_infinity_polynomial_form (v : RatFunc k) (deg : max v.num.natDegree v.denom.natDegree=3)
    (inf : infinityIndex v.num v.denom=3) :
    ∃ P : Polynomial k, P.natDegree=3 ∧
      (v=algebraMap (Polynomial k) (RatFunc k) P ∨
        ∃ b : k, v=RatFunc.C b + (algebraMap (Polynomial k) (RatFunc k) P)⁻¹) := by
  have nc (b : k) : v.num-C b*v.denom ≠ 0 := by
    intro hz
    have eqn := sub_eq_zero.mp hz
    have cd := natDegree_eq_zero_of_isUnit (v.isCoprime_num_denom.symm.isUnit_of_dvd ⟨C b,eqn.trans (mul_comm _ _)⟩)
    have low := natDegree_C_mul_le b v.denom
    rw [← eqn,cd] at low
    omega
  have shifted (b : k) (dd : v.denom.natDegree=3) (constant : (v.num-C b*v.denom).natDegree=0) :
      ∃ P : Polynomial k, P.natDegree=3 ∧ ∃ b : k, v=RatFunc.C b+(algebraMap (Polynomial k) (RatFunc k) P)⁻¹ := by
    have eqn := eq_C_of_natDegree_eq_zero constant
    have cn : (v.num-C b*v.denom).coeff 0 ≠ 0 := fun z => nc b (eqn.trans (by simp [z]))
    obtain ⟨P,d,h⟩ := constant_fibre_normal_form v b _ cn dd eqn
    exact ⟨P,d,b,h⟩
  unfold infinityIndex at inf
  split at inf
  · obtain ⟨P,d,b,h⟩ := shifted 0 (by omega) (by simp; omega)
    exact ⟨P,d,Or.inr ⟨b,h⟩⟩
  · split at inf
    · have eqn := eq_C_of_natDegree_eq_zero (show v.denom.natDegree=0 by omega)
      let c := v.denom.coeff 0
      have cn : c ≠ 0 := fun z => v.denom_ne_zero (eqn.trans (by change C c=0; rw [z,map_zero]))
      refine ⟨C c⁻¹*v.num,by rw [natDegree_C_mul (inv_ne_zero cn)]; omega,Or.inl ?_⟩
      conv_lhs => rw [← RatFunc.num_div_denom v]
      rw [eqn,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_C,map_inv₀]
      change _ / RatFunc.C c = (RatFunc.C c)⁻¹ * _
      rw [div_eq_mul_inv,mul_comm]
    · obtain ⟨P,d,b,h⟩ := shifted (v.num.leadingCoeff/v.denom.leadingCoeff) (by omega) (by omega)
      exact ⟨P,d,Or.inr ⟨b,h⟩⟩
end
end CubicRamification
