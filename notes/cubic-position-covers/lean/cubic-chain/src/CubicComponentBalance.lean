import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace CubicComponentBalance
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The base parameter on the generic q-line, with x the polynomial variable. -/
noncomputable def parameter (q : K) : K[X] := X * (2 - C (3*q) * X)

/-- Reflection in the two components fixes every polynomial in r. -/
theorem scalar_balance (q : K) (hq : q ≠ 0) (p : K[X]) :
    (p.comp (parameter q)).rootMultiplicity 0 =
    (p.comp (parameter q)).rootMultiplicity (2/(3*q)) := by
  let b : K := 2/(3*q)
  have hb : (3*q)*b = 2 := by dsimp [b]; field_simp
  have hc : C (3*q) * C b = (2 : K[X]) := by
    rw [← map_mul, hb]; exact map_ofNat _ 2
  have fixed : (parameter q).comp (C (-1) * X + C b) = parameter q := by
    simp only [parameter, mul_comp, sub_comp, ofNat_comp, C_comp, X_comp, map_neg, map_one, neg_one_mul]
    linear_combination (2*X - C b) * hc
  have h := rootMultiplicity_comp_C_mul_X_add_C (p.comp (parameter q)) (-1) b 0
    (isUnit_neg_one : IsUnit (-1 : K))
  rw [comp_assoc, fixed] at h
  simpa [b] using h

/-- Order of a nonzero position fraction presented by a numerator and denominator. -/
noncomputable def fractionOrder (a : K) (p s : K[X]) : ℤ :=
  (p.rootMultiplicity a : ℤ) - s.rootMultiplicity a

omit [CharZero K] in
/-- Cross multiplication proves independence from a nonzero fraction presentation. -/
theorem fractionOrder_congr (a : K) {p s f g : K[X]}
    (hp : p ≠ 0) (hs : s ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (h : p*g = f*s) : fractionOrder a p s = fractionOrder a f g := by
  have eqn := congrArg (rootMultiplicity a) h
  rw [rootMultiplicity_mul (mul_ne_zero hp hg), rootMultiplicity_mul (mul_ne_zero hf hs)] at eqn
  unfold fractionOrder
  omega

/-- Hence the component orders agree on rational expressions in the base parameter. -/
theorem rational_scalar_balance (q : K) (hq : q ≠ 0) (p s : K[X]) :
    fractionOrder 0 (p.comp (parameter q)) (s.comp (parameter q)) =
    fractionOrder (2/(3*q)) (p.comp (parameter q)) (s.comp (parameter q)) := by
  simp only [fractionOrder, scalar_balance q hq]

/-- The same base parameter is a uniformizer at both generic components. -/
theorem parameter_orders (q : K) (hq : q ≠ 0) :
    (parameter q).rootMultiplicity 0 = 1 ∧
    (parameter q).rootMultiplicity (2/(3*q)) = 1 := by
  have hy : ¬ IsRoot (2 - C (3*q) * X) 0 := by simp [IsRoot]
  have hn : (2 - C (3*q) * X) ≠ 0 := fun h => hy (by rw [h]; exact Polynomial.eval_zero)
  have hx : (X : K[X]).rootMultiplicity 0 = 1 := by
    simpa using (rootMultiplicity_X_sub_C_self (x := (0 : K)))
  have h0 : (parameter q).rootMultiplicity 0 = 1 := by
    rw [parameter, rootMultiplicity_mul (mul_ne_zero X_ne_zero hn), hx, rootMultiplicity_eq_zero hy]
  have eqn := scalar_balance q hq (X : K[X])
  simpa using And.intro h0 ((by simpa using eqn : (parameter q).rootMultiplicity 0 =
    (parameter q).rootMultiplicity (2/(3*q))).symm.trans h0)

/-- The two component orders of x^d, in particular x³, differ for d positive. -/
theorem position_orders (q : K) (hq : q ≠ 0) (d : ℕ) :
    (X^d : K[X]).rootMultiplicity 0 = d ∧
    (X^d : K[X]).rootMultiplicity (2/(3*q)) = 0 := by
  constructor
  · simpa using rootMultiplicity_X_sub_C_pow (0 : K) d
  · apply rootMultiplicity_eq_zero
    simpa [IsRoot] using pow_ne_zero d (div_ne_zero (by norm_num : (2 : K) ≠ 0)
      (mul_ne_zero (by norm_num : (3 : K) ≠ 0) hq))

end CubicComponentBalance
