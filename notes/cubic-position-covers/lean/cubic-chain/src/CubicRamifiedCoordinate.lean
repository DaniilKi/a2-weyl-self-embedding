import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FieldSimp

namespace CubicRamification
open PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem binomial_power (r : ℚ) (n : ℕ) :
    (binomialSeries K r)^n = binomialSeries K ((n : ℚ)*r) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,← binomialSeries_add,Nat.cast_succ,add_mul,one_mul]

/-- A unit with constant term one has an e-th root with constant term one
over the original characteristic-zero field. -/
theorem normalized_unit_root (g : PowerSeries K) (hg : constantCoeff g = 1) (e : ℕ) (he : e ≠ 0) :
    ∃ h : PowerSeries K, constantCoeff h = 1 ∧ h^e = g := by
  let v := g-1
  have hv : constantCoeff v = 0 := by simp [v,hg]
  have sub : HasSubst v := HasSubst.of_constantCoeff_zero' hv
  let F := binomialSeries K (e : ℚ)⁻¹
  refine ⟨F.subst v,?_,?_⟩
  · rw [constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero hv F]; simp [F]
  · dsimp only [F]
    rw [← subst_pow sub,binomial_power,mul_inv_cancel₀ (by exact_mod_cast he)]
    have one : binomialSeries K (1 : ℚ) = 1+X := by simpa using (binomialSeries_nat (R := ℚ) (A := K) 1)
    rw [one,subst_add sub,subst_X sub]
    rw [← coe_substAlgHom sub,map_one]; dsimp [v]; abel

/-- A nonzero series of positive order e becomes its leading coefficient
times z^e under an invertible formal change of coordinate. Both substitutions
are supplied. Scaling the target parameter removes the leading coefficient. -/
theorem monomial_coordinate (U : PowerSeries K) (e : ℕ) (he : e ≠ 0) (ord : U.order = e) :
    ∃ S T : PowerSeries K, constantCoeff S = 0 ∧ coeff 1 S = 1 ∧ constantCoeff T = 0 ∧
      S.subst T = X ∧ T.subst S = X ∧ U.subst T = C (coeff e U)*X^e := by
  have et : U.order.toNat = e := by rw [ord]; simp
  have nonzero : U ≠ 0 := fun h => by simp [h] at ord
  let c := coeff e U
  have hc : c ≠ 0 := by simpa only [et] using coeff_order nonzero
  let A := divXPowOrder U
  have base : constantCoeff A = c := by dsimp only [A,c]; rw [constantCoeff_divXPowOrder,et]
  have unit : constantCoeff (C c⁻¹ * A) = 1 := by simp [base,hc]
  obtain ⟨h,hh,power⟩ := normalized_unit_root _ unit e he
  let S := X*h
  have first : coeff 1 S = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply] at hh
    simpa only [S,mul_comm X,coeff_succ_mul_X] using hh
  have hs : constantCoeff S = 0 := by simp [S]
  have invert : IsUnit (coeff 1 S) := first ▸ isUnit_one
  let T := substInvOfIsUnit S invert
  have st : S.subst T = X := S.subst_substInvOfIsUnit_right hs invert
  have ts : T.subst S = X := S.subst_substInvOfIsUnit_left hs invert
  have t0 : constantCoeff T = 0 := S.constantCoeff_substInvOfIsUnit invert
  have ht : HasSubst T := HasSubst.of_constantCoeff_zero' t0
  refine ⟨S,T,hs,first,t0,st,ts,?_⟩
  have factor : C c * S^e = U := by
    have cancel : C c*(C c⁻¹*A) = A := by rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
    rw [show S^e=X^e*h^e from mul_pow _ _ _,power,mul_left_comm (C c),cancel,← et]
    exact X_pow_order_mul_divXPowOrder
  calc
    U.subst T = (C c*S^e).subst T := congrArg (fun f : PowerSeries K => f.subst T) factor.symm
    _ = _ := by rw [subst_mul ht,subst_pow ht,st,subst_C]; rfl

end
end CubicRamification
