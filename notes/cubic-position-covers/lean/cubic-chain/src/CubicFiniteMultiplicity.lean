import CubicPolarNormalization
import CubicRationalGerm

namespace CubicRamification
open PowerSeries
noncomputable section
variable {K F : Type*} [Field K] [CharZero K] [Field F]

def expandedGerm (e : ℕ) (he : e ≠ 0) : PowerSeries K →+* Meromorphic K :=
  (series K).comp (expand e he).toRingHom

theorem expandedGerm_injective (e : ℕ) (he : e ≠ 0) : Function.Injective (expandedGerm (K := K) e he) := by
  intro f g eqn
  have H := (IsFractionRing.injective (PowerSeries K) (Meromorphic K)) eqn
  change expand e he f = expand e he g at H
  ext j
  simpa only [coeff_expand_mul] using congrArg (coeff (R := K) (e*j)) H

theorem finite_target_polynomial (ι : F →+* K) (e : ℕ) (he : e ≠ 0) (b : K) (p : Polynomial F) :
    p.eval₂ (((series K).comp C).comp ι) (series K (C b+X^e)) =
      expandedGerm e he (germ b (p.map ι)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval₂_add,Polynomial.map_add,germ,Polynomial.add_comp,Polynomial.coe_add,map_add] using congrArg₂ (·+·) hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X]
    change series K (C (ι a)) * (series K (C b+X^e))^n = _
    simp [expandedGerm,germ,Polynomial.mul_comp,Polynomial.pow_comp,expand_C,add_comm]

/-- A regular rational principal coefficient in the ramified target parameter
has no reduced denominator zero at the target value. Its order is exactly
the multiplicity of the specialized numerator there. -/
theorem finite_principal_multiplicity (e : ℕ) (he : e ≠ 0) (b : K) (N D : Polynomial K)
    (cop : IsCoprime N D) (nz : N ≠ 0) (dz : D ≠ 0) (f : PowerSeries K)
    (eqn : expandedGerm e he (germ b N) / expandedGerm e he (germ b D) = expandedGerm e he f) :
    D.eval b ≠ 0 ∧ f.order.toNat = N.rootMultiplicity b := by
  let φ := expandedGerm (K := K) e he
  have inj := expandedGerm_injective (K := K) e he
  have gd : germ b D ≠ 0 := by
    intro hd
    have order := germ_order b D dz
    rw [hd,order_zero] at order
    exact ENat.top_ne_natCast _ order
  have id := (div_eq_iff ((map_ne_zero_iff φ inj).mpr gd)).mp eqn
  have products : germ b N = f*germ b D := inj (id.trans (φ.map_mul _ _).symm)
  have den : D.eval b ≠ 0 := by
    intro root
    have eq := congrArg (constantCoeff (R := K)) products
    rw [germ_residue,map_mul,germ_residue,root,mul_zero] at eq
    obtain ⟨A,B,H⟩ := cop
    have impossible := congrArg (Polynomial.eval b) H
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,root,eq,mul_zero,mul_zero,zero_add,Polynomial.eval_one] at impossible
    exact zero_ne_one impossible
  have od : (germ b D).order = 0 := by
    by_contra! z
    exact den ((germ_residue b D).symm.trans (order_ne_zero_iff_constCoeff_eq_zero.mp z))
  have val := germ_order b N nz
  rw [products,order_mul,od,add_zero] at val
  exact ⟨den,by rw [val]; simp⟩

end
end CubicRamification
