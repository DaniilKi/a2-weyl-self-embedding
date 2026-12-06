import CubicChartReduction
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace CubicComponentBalance.Chart
open MvPolynomial

theorem prime_x : Prime x := by
  let e := finSuccEquiv ℚ 1
  apply (MulEquiv.prime_iff e).mp
  change Prime ((finSuccEquiv ℚ 1) (X 0))
  rw [finSuccEquiv_X_zero]
  exact Polynomial.prime_X

theorem prime_y : Prime y := by
  let e := finSuccEquiv ℚ 1
  apply (MulEquiv.prime_iff e).mp
  let q' : MvPolynomial (Fin 1) ℚ := X 0
  have eqn : e y = Polynomial.C (-3*q')*Polynomial.X + Polynomial.C 2 := by
    change finSuccEquiv ℚ 1 (2-3*X 0*X (Fin.succ (0 : Fin 1))) = _
    simp only [map_sub, map_ofNat, map_mul, finSuccEquiv_X_zero, finSuccEquiv_X_succ,
      map_neg, q']
    ring
  rw [eqn]
  apply Irreducible.prime
  apply Polynomial.irreducible_C_mul_X_add_C
  · apply mul_ne_zero _ (MvPolynomial.X_ne_zero _)
    intro h
    have hz := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℚ))) h
    norm_num [map_ofNat] at hz
  · apply IsCoprime.isRelPrime
    refine ⟨0, C (1/2 : ℚ), ?_⟩
    rw [zero_mul,zero_add, ← map_ofNat (C : ℚ →+* MvPolynomial (Fin 1) ℚ) 2, ← map_mul]
    norm_num

/-- The output filtration on chart operators: a power of the component
equation divides every output polynomial. -/
def orderAtLeast (f : A) (n : ℕ) (T : longitudinal) : Prop := ∀ a : A, f^n ∣ T.val a

theorem order_zero_iff_survives (f : A) (hf : f=x ∨ f=y) (T : longitudinal) :
    ¬ orderAtLeast f 1 T ↔ componentReduction f hf T ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    apply Submodule.linearMap_qext
    apply LinearMap.ext
    intro a
    apply (Submodule.Quotient.mk_eq_zero (boundary f)).mpr
    exact Ideal.mem_span_singleton.mpr (by simpa using h a)
  · intro h a
    have e := LinearMap.congr_fun h (Submodule.Quotient.mk a)
    have hm := (Submodule.Quotient.mk_eq_zero (boundary f)).mp
      (show Submodule.Quotient.mk (T.val a) = 0 from e)
    simpa using (Ideal.mem_span_singleton.mp hm)

/-- Powers of r shift the output order by exactly their exponent on either
component. No multiplicativity assumption about differential operators is needed. -/
theorem parameter_order_shift (f g : A) (hr : x*y=f*g) (hf : f ≠ 0)
    (hc : IsCoprime f g) (T : longitudinal) (i n : ℕ) :
    orderAtLeast f (i+n) (coefficient (x*y)^i*T) ↔ orderAtLeast f n T := by
  have he (a : A) : ((coefficient (x*y)^i*T).val a) = f^i*(g^i*T.val a) := by
    rw [← map_pow, hr, mul_pow]
    change (f^i*g^i)*T.val a = _
    rw [mul_assoc]
  simp only [orderAtLeast, he, pow_add, mul_dvd_mul_iff_left (pow_ne_zero i hf)]
  constructor
  · intro h a
    exact (show IsCoprime (f^n) (g^i) from hc.pow_left.pow_right).dvd_of_dvd_mul_left (h a)
  · intro h a
    exact dvd_mul_of_dvd_right (h a) _

end CubicComponentBalance.Chart
