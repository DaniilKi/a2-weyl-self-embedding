import Mathlib.FieldTheory.RatFunc.AsPolynomial
import CubicComponentBalance
import Mathlib.Algebra.Polynomial.FieldDivision

namespace CubicComponentBalance
open Polynomial

variable {k K : Type*} [Field k] [Field K] [CharZero k] [CharZero K]

/-- After cancelling x in s=x p(r)/(r d(r)), this is its denominator factor r/x. -/
noncomputable def otherFactor (q : K) : K[X] := 2 - C (3*q)*X

/-- If the base scalar has a simple pole, the marked coordinate s specializes to
a=p(0)/(2d(0)) on x=0. Its difference from a has exact order one there. -/
theorem simple_pole_mark (f : k →+* K) (q : K) (generic : ∀ t, q ≠ f t)
    (p d : k[X]) (a : k) (ha : a ≠ 0) (hd : d.eval 0 ≠ 0)
    (residue : p.eval 0 = 2*a*d.eval 0) :
    let N := (p.map f).comp (parameter q)
    let D := otherFactor q * (d.map f).comp (parameter q)
    fractionOrder 0 (N - C (f a)*D) D = 1 := by
  intro N D
  let A := p.derivative.eval 0
  let B := d.derivative.eval 0
  have eval0 (P : k[X]) : (P.map f).eval 0 = f (P.eval 0) := by
    simpa only [map_zero] using (eval_map_apply (p := P) (f := f) 0)
  have d0 : D.eval 0 = 2 * f (d.eval 0) := by
    simp [D, otherFactor, parameter, eval_comp, eval0]
  have hD : ¬ D.IsRoot 0 := by
    rw [IsRoot,d0]; exact mul_ne_zero (by norm_num) (by simpa using f.injective.ne_iff.mpr hd)
  let M := N - C (f a)*D
  have root : M.IsRoot 0 := by
    simp [M,IsRoot,N,eval_comp,parameter,d0,eval0,residue,map_ofNat]; ring
  have slope : M.derivative.eval 0 = 2*f A - f a*((-(3*q))*f (d.eval 0)+2*(2*f B)) := by
    simp [M,N,D,otherFactor,parameter,derivative_comp,derivative_map,eval_comp,eval0,A,B]
  have simple : ¬ M.derivative.IsRoot 0 := by
    rw [IsRoot,slope]
    intro h
    apply generic ((4*a*B-2*A)/(3*a*d.eval 0))
    rw [map_div₀,eq_div_iff]
    · simp only [map_sub,map_mul,map_ofNat]; linear_combination h
    · simpa only [ne_eq, map_eq_zero] using (mul_ne_zero (mul_ne_zero (by norm_num : (3 : k) ≠ 0) ha) hd)
  have hn : M ≠ 0 := fun h => simple (by simp [h,IsRoot])
  have pos := (rootMultiplicity_pos hn).mpr root
  have upper : ¬ 1 < M.rootMultiplicity 0 := fun h =>
    simple ((one_lt_rootMultiplicity_iff_isRoot hn).mp h).2
  change (M.rootMultiplicity 0 : ℤ) - D.rootMultiplicity 0 = 1
  rw [rootMultiplicity_eq_zero hD]
  omega

/-- For an arbitrary rational scalar c(r), multiplication by x adds exactly
one to the first component order and leaves the second order unchanged. -/
theorem marked_orders (q : K) (hq : q ≠ 0) (p d : K[X])
    (hn : p.comp (parameter q) ≠ 0) :
    let N := p.comp (parameter q)
    let D := d.comp (parameter q)
    let b := 2/(3*q)
    fractionOrder 0 (X*N) D = fractionOrder b N D + 1 ∧
      fractionOrder b (X*N) D = fractionOrder b N D := by
  intro N D b
  have hx := position_orders q hq 1
  simp only [pow_one] at hx
  have bal := rational_scalar_balance q hq p d
  change fractionOrder 0 N D = fractionOrder b N D at bal
  have addX (t : K) : fractionOrder t (X*N) D =
      fractionOrder t N D + X.rootMultiplicity t := by
    unfold fractionOrder
    rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero hn),Nat.cast_add]
    ring
  rw [addX,addX,bal,hx.1,hx.2]
  simp

/-- The other endpoint of the same simple-pole chart is a simple pole of s. -/
theorem simple_pole_second (q : K) (hq : q ≠ 0) (p d : K[X])
    (hp : p.eval 0 ≠ 0) (hd : d.eval 0 ≠ 0) :
    fractionOrder (2/(3*q)) (p.comp (parameter q))
      (otherFactor q * d.comp (parameter q)) = -1 := by
  let b := 2/(3*q)
  have hb : 3*q*b = 2 := by dsimp [b]; field_simp
  have zero : (parameter q).eval b = 0 := by simp [parameter,hb]
  have nonroot (P : K[X]) (hP : P.eval 0 ≠ 0) : ¬ (P.comp (parameter q)).IsRoot b := by
    simpa [IsRoot,eval_comp,zero] using hP
  have nozero (P : K[X]) (hP : P.eval 0 ≠ 0) : P.comp (parameter q) ≠ 0 :=
    fun h => nonroot P hP (by simp [h,IsRoot])
  have hy : otherFactor q ≠ 0 := fun h => by
    have eqn := congrArg (Polynomial.eval 0) h
    simp [otherFactor] at eqn
  have orders := (parameter_orders q hq).2
  change (X * otherFactor q).rootMultiplicity b = 1 at orders
  have hx := (position_orders q hq 1).2
  simp only [pow_one] at hx
  rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero hy), hx, zero_add] at orders
  change (Polynomial.rootMultiplicity b _ : ℤ) - Polynomial.rootMultiplicity b _ = -1
  rw [rootMultiplicity_mul (mul_ne_zero hy (nozero d hd)),orders,
      rootMultiplicity_eq_zero (nonroot d hd),rootMultiplicity_eq_zero (nonroot p hp)]
  decide

/-- The exceptional marking on the generic q-line: s-a is a uniformizer at
the finite mark, and s has a simple pole at the other mark. -/
theorem generic_simple_pole (p d : k[X]) (hp : p.eval 0 ≠ 0) (hd : d.eval 0 ≠ 0) :
    let f := algebraMap k (RatFunc k)
    let q : RatFunc k := RatFunc.X
    let a := p.eval 0 / (2*d.eval 0)
    let N := (p.map f).comp (parameter q)
    let D := otherFactor q * (d.map f).comp (parameter q)
    fractionOrder 0 (N - C (f a)*D) D = 1 ∧ fractionOrder (2/(3*q)) N D = -1 := by
  intro f q a N D
  have generic (u : k) : q ≠ f u := fun h =>
    (RatFunc.transcendental_X (K := k)) (by change IsAlgebraic k q; rw [h]; exact isAlgebraic_algebraMap u)
  have denom : 2*d.eval 0 ≠ 0 := mul_ne_zero (by norm_num) hd
  have res : p.eval 0 = 2*a*d.eval 0 := by dsimp [a]; field_simp
  have nz (P : k[X]) (h : P.eval 0 ≠ 0) : (P.map f).eval 0 ≠ 0 := by
    have H := eval_map_apply (p := P) (f := f) 0
    simp only [map_zero] at H
    rw [H]; simpa using f.injective.ne_iff.mpr h
  exact ⟨simple_pole_mark f q generic p d a (div_ne_zero hp denom) hd res,
    simple_pole_second q (by simpa using generic 0) _ _ (nz p hp) (nz d hd)⟩

end CubicComponentBalance
