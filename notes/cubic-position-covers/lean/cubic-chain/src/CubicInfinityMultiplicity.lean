import CubicFiniteMultiplicity
import Mathlib.Algebra.Polynomial.Reverse

namespace CubicRamification
open PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem reverse_germ (e : ℕ) (he : e ≠ 0) (p : Polynomial K) :
    let φ := expandedGerm (K := K) e he
    let y := φ X
    p.eval₂ ((series K).comp C) y⁻¹ = φ (germ 0 p.reverse) * (y⁻¹)^p.natDegree := by
  intro φ y
  have ny : y ≠ 0 := (map_ne_zero_iff _ (expandedGerm_injective e he)).mpr X_ne_zero
  let : Invertible y⁻¹ := invertibleOfNonzero (inv_ne_zero ny)
  have eqn := Polynomial.eval₂_reverse_mul_pow ((series K).comp C) y⁻¹ p
  rw [invOf_eq_inv,inv_inv] at eqn
  have rev := finite_target_polynomial (RingHom.id K) e he 0 p.reverse
  have ev : y = series K (X^e) := by change series K (expand e he X) = _; rw [expand_X]
  simp only [RingHom.comp_id,Polynomial.map_id,map_zero,zero_add,← ev] at rev
  exact eqn.symm.trans (congrArg (fun x => x*(y⁻¹)^p.natDegree) rev)

private theorem cross_at_infinity {L : Type*} [Field L] (f y A B : L) (ny : y ≠ 0) (nb : B ≠ 0) (n d j : ℕ)
    (eqn : (A*(y⁻¹)^n)/(B*(y⁻¹)^d)*(-(y^2))^j = f) :
    f*B*y^n = A*(-1)^j*y^(d+2*j) := by
  rw [← eqn,pow_add,pow_mul,neg_eq_neg_one_mul (y^2),mul_pow]
  simp only [inv_pow]
  field_simp [ny,nb]
  <;> ring

/-- In the reciprocal chart the order of a nonzero regular principal tensor
of degree j is 2j + deg D - deg N for the reduced rational coefficient N/D. -/
theorem infinity_principal_degree (e : ℕ) (he : e ≠ 0) (N D : Polynomial K)
    (nz : N ≠ 0) (dz : D ≠ 0) (j : ℕ) (f : PowerSeries K) :
    let φ := expandedGerm (K := K) e he
    let t := φ X
    N.eval₂ ((series K).comp C) t⁻¹ / D.eval₂ ((series K).comp C) t⁻¹ * (-(t^2))^j = φ f →
      f.order.toNat + N.natDegree = D.natDegree + 2*j := by
  intro φ t eqn
  have inj := expandedGerm_injective (K := K) e he
  have revunit (p : Polynomial K) (hp : p ≠ 0) : constantCoeff (germ 0 p.reverse) ≠ 0 := by
    rw [germ_residue,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  have revnz (p : Polynomial K) (hp : p ≠ 0) : germ 0 p.reverse ≠ 0 := by
    intro hz; exact revunit p hp (hz ▸ map_zero _)
  have order0 (p : Polynomial K) (hp : p ≠ 0) : (germ 0 p.reverse).order=0 := by
    by_contra! ho; exact revunit p hp (order_ne_zero_iff_constCoeff_eq_zero.mp ho)
  rw [reverse_germ,reverse_germ] at eqn
  have H := cross_at_infinity (φ f) t _ _ ((map_ne_zero_iff _ inj).mpr X_ne_zero)
    ((map_ne_zero_iff _ inj).mpr (revnz D dz)) N.natDegree D.natDegree j eqn
  have id : f*germ 0 D.reverse*X^N.natDegree =
      germ 0 N.reverse*(-1)^j*X^(D.natDegree+2*j) := by
    apply inj
    simpa only [map_mul,map_pow,map_neg,map_one] using H
  have fn : f ≠ 0 := by
    intro hz
    rw [hz,zero_mul,zero_mul] at id
    exact mul_ne_zero (mul_ne_zero (revnz N nz) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) (pow_ne_zero _ X_ne_zero) id.symm
  have sign : ((-1 : PowerSeries K)^j).order = 0 := by simp [order_pow]
  have ord := congrArg PowerSeries.order id
  rw [order_mul,order_mul,order0 D dz,add_zero,order_X_pow,order_mul,order_mul,order0 N nz,sign,zero_add,zero_add,
      order_X_pow,← coe_toNat_order fn] at ord
  exact_mod_cast ord

end
end CubicRamification
