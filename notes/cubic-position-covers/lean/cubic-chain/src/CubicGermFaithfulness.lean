import CubicRepresentedDescent
import CubicGermOrder

namespace CubicOreDescent
open AlgebraicAnalysis OreDivision OreAssociativity Polynomial CubicPrincipalCoefficient
noncomputable section

/-- Coefficients embed and the momentum has a unit commutator with a scalar
coordinate. These conditions make the operator representation faithful. -/
theorem oreLift_injective {F D : Type*} [Ring F] [DivisionRing D] [CharZero D]
    (d : OreDivisionDerivation F) (A : OreAmbient F D d) (u : D) (inj : Function.Injective A.embed)
    (unit : bracket u A.x=1) (fixed : ∀ a, Commute (A.embed a) u) : Function.Injective (oreLift d A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨p,rfl⟩ := normalForm_surjective _ z
  by_contra! nz
  have hp : p ≠ 0 := fun h => nz (by rw [h,normalForm_zero])
  have eqn := congrArg (diff u p.natDegree) hz
  rw [oreLift_normalForm,OreAmbient.eval,Polynomial.sum_over_range _ (by simp),
    principal u A.x 1 unit (sub_eq_zero.mpr (Commute.one_left u).eq) _
      (fun i => sub_eq_zero.mpr (fixed (p.coeff i)).eq),map_zero,one_pow,nsmul_eq_mul,mul_one] at eqn
  have lead := (map_ne_zero_iff A.embed inj).mpr (leadingCoeff_ne_zero.mpr hp)
  exact mul_ne_zero lead (by exact_mod_cast Nat.factorial_ne_zero p.natDegree) eqn

/-- Remove possible zero top coefficients without changing the represented operator. -/
theorem trim_order {F D : Type*} [Ring F] [Ring D] (f : F →+* D) (V : D) (a : ℕ → F) {n : ℕ}
    (nz : (∑ i ∈ Finset.range (n+1), f (a i)*V^i) ≠ 0) :
    ∃ j, a j ≠ 0 ∧ (∑ i ∈ Finset.range (n+1), f (a i)*V^i) =
      ∑ i ∈ Finset.range (j+1), f (a i)*V^i := by
  induction n with
  | zero => exact ⟨0,fun h => nz (by simp [h]),rfl⟩
  | succ n ih =>
    by_cases h : a (n+1) = 0
    · rw [Finset.sum_range_succ,h,map_zero,zero_mul,add_zero] at nz ⊢
      exact ih nz
    · exact ⟨n+1,h,rfl⟩

end
end CubicOreDescent
