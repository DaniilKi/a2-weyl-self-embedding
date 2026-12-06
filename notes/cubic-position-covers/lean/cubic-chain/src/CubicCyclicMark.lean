import CubicProjectiveValues

namespace CubicComponentBalance.Chart
open Polynomial
noncomputable section

/-- Substitute the original chart parameter r=xy into a rational polynomial. -/
def inParameter (p : Polynomial ℚ) : A := p.eval₂ MvPolynomial.C (x*y)

def rationalForm (a b : ℚ) (N D : A) : A :=
  MvPolynomial.C a * N + MvPolynomial.C b * D

private theorem x_value (u : LineField) : boundaryValue u x = u := by
  simp [boundaryValue,lineCoordinate,x,MvPolynomial.finSuccEquiv_X_zero]

private theorem q_value (u : LineField) : boundaryValue u q = lineQ := by
  change boundaryValue u (MvPolynomial.X (Fin.succ (0 : Fin 1))) = _
  change (((MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ (0 : Fin 1)))).map (algebraMap BasePolys LineField)).eval u) = _
  rw [MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C,eval_C]; rfl

private theorem y_value (u : LineField) : boundaryValue u y = 2-3*u*lineQ := by
  change boundaryValue u (2-3*x*q) = _
  rw [map_sub,map_mul,map_mul,map_ofNat,map_ofNat,x_value,q_value]

private theorem parameter_value (u : LineField) (hr : boundaryValue u (x*y) = 0)
    (p : Polynomial ℚ) : boundaryValue u (inParameter p) = (p.coeff 0 : LineField) := by
  unfold inParameter
  rw [hom_eval₂,hr,eval₂_at_zero,eq_ratCast]

private theorem form_value (u : LineField) (a b : ℚ) (N D : A) :
    boundaryValue u (rationalForm a b N D) = a*boundaryValue u N+b*boundaryValue u D := by
  simp only [rationalForm,map_add,map_mul]
  rw [show boundaryValue u (MvPolynomial.C a) = (a : LineField) from eq_ratCast ((boundaryValue u).comp MvPolynomial.C) a,
    show boundaryValue u (MvPolynomial.C b) = (b : LineField) from eq_ratCast ((boundaryValue u).comp MvPolynomial.C) b]

/-- With c=p/(r d), the marked coordinate s=xc is p(r)/(y d(r)).
Every rational fractional linear change of s followed by cubing is excluded
from every regular longitudinal Weyl division subring. -/
theorem simple_pole_mobius_cube_excluded (p d : Polynomial ℚ) (hp : p.coeff 0 ≠ 0) (hd : d.coeff 0 ≠ 0)
    (a b c e : ℚ) (det : a*e-b*c ≠ 0) :
    let N := inParameter p
    let D := y * inParameter d
    let U := (rationalForm a b N D)^3
    let V := (rationalForm c e N D)^3
    let z := (embedChart (coefficient V))⁻¹ * embedChart (coefficient U)
    ∀ P Q : longitudinal, Q*P-P*Q = 1 → z ∉ generatedOverParameter (embedChart P) (embedChart Q) := by
  intro N D U V z P Q br
  let : CharZero BasePolys := charZero_of_injective_ringHom (MvPolynomial.C_injective (R := ℚ) (σ := Fin 1))
  let : CharZero LineField := charZero_of_injective_algebraMap (IsFractionRing.injective BasePolys LineField)
  let v : LineField := 2/(3*lineQ)
  have nq : lineQ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero _)
  have y0 : boundaryValue 0 y = 2 := by simp [y_value]
  have yv : boundaryValue v y = 0 := by rw [y_value]; dsimp [v]; field_simp; ring
  have ru : boundaryValue 0 (x*y) = 0 := by simp [x_value]
  have rv : boundaryValue v (x*y) = 0 := by simp [yv]
  have first (s t : ℚ) : boundaryValue 0 ((rationalForm s t N D)^3) =
      (((s*p.coeff 0+t*(2*d.coeff 0))^3 : ℚ) : LineField) := by
    simp only [map_pow,form_value,N,D,map_mul,parameter_value 0 ru,y0,Rat.cast_pow,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat]
  have second (s t : ℚ) : boundaryValue v ((rationalForm s t N D)^3) =
      (((s*p.coeff 0)^3 : ℚ) : LineField) := by
    simp [form_value,N,D,yv,parameter_value v rv]
  have hV : V ≠ 0 := by
    intro h
    have at0 := first c e
    have atv := second c e
    change boundaryValue 0 V = _ at at0
    change boundaryValue v V = _ at atv
    rw [h,map_zero] at at0 atv
    have zeroV : (c*p.coeff 0)^3 = 0 := by exact_mod_cast atv.symm
    have zeroU : (c*p.coeff 0+e*(2*d.coeff 0))^3 = 0 := by exact_mod_cast at0.symm
    have hc : c = 0 := (mul_eq_zero.mp (pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp zeroV)).resolve_right hp
    have he : e = 0 := by simpa [hc,hd] using zeroU
    exact det (by simp [hc,he])
  have nonzero : embedChart (coefficient V) ≠ 0 := by
    intro h
    have eqn := embedChart_injective (h.trans embedChart.map_zero.symm)
    have out := congrArg (fun T : longitudinal => T.val 1) eqn
    change V * 1 = 0 at out
    exact hV (by simpa using out)
  have frac : embedChart (coefficient V)*z = embedChart (coefficient U) := by
    simp only [z,← mul_assoc,mul_inv_cancel₀ nonzero,one_mul]
  apply distinct_rational_values_excluded U V z frac
    ((a*p.coeff 0+b*(2*d.coeff 0))^3) ((c*p.coeff 0+e*(2*d.coeff 0))^3)
    ((a*p.coeff 0)^3) ((c*p.coeff 0)^3) _ 1 1 one_ne_zero one_ne_zero
    (by simpa only [mul_one] using first a b) (by simpa only [mul_one] using first c e)
    (by simpa only [mul_one] using second a b) (by simpa only [mul_one] using second c e) P Q br
  intro eqn
  rw [← mul_pow,← mul_pow] at eqn
  have inj (m n : ℚ) (h : m^3=n^3) : m=n := by
    have H := CubicDescentBounds.rational_projective_cube_injective (a₁ := some m) (a₂ := some n)
    exact Option.some.inj (H (congrArg some h))
  have eq := inj _ _ eqn
  apply (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2:ℚ) ≠ 0) hp) hd) det)
  linear_combination eq

/-- Regeneration is impossible for any second generator of this marked cyclic lift. -/
theorem simple_pole_cyclic_no_regeneration (p d : Polynomial ℚ) (hp : p.coeff 0 ≠ 0) (hd : d.coeff 0 ≠ 0)
    (a b c e : ℚ) (det : a*e-b*c ≠ 0) (W : Ambient) (P Q : longitudinal) (br : Q*P-P*Q = 1) :
    let N := inParameter p
    let D := y * inParameter d
    let U := (rationalForm a b N D)^3
    let V := (rationalForm c e N D)^3
    let z := (embedChart (coefficient V))⁻¹ * embedChart (coefficient U)
    generatedOverParameter z W ≠ generatedOverParameter (embedChart P) (embedChart Q) := by
  intro N D U V z h
  apply simple_pole_mobius_cube_excluded p d hp hd a b c e det P Q br
  change z ∈ generatedOverParameter (embedChart P) (embedChart Q)
  rw [← h]
  exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))

end
end CubicComponentBalance.Chart
