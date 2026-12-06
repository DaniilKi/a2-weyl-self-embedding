import CubicRegularLineBalance
import CubicDescentBounds

namespace CubicComponentBalance.Chart
open Polynomial
noncomputable section

def boundaryValue (u : LineField) : A →+* LineField :=
  (evalRingHom u).comp ((mapRingHom (algebraMap BasePolys LineField)).comp lineCoordinate.toRingHom)

private def pos : A →+* Ambient := embedChart.comp coefficient.toRingHom

private theorem pos_injective : Function.Injective pos := by
  intro p d eqn
  have h := embedChart_injective eqn
  have out := congrArg (fun T : longitudinal => T.val 1) h
  change p * 1 = d * 1 at out
  simpa using out

private theorem value_constant (u : LineField) (t : ℚ) :
    boundaryValue u (MvPolynomial.C t) = (t : LineField) :=
  eq_ratCast ((boundaryValue u).comp MvPolynomial.C) t

/-- A scalar of a regular Weyl pair cannot specialize to two distinct rational
projective values, including poles. The target parameter is the quotient of
the two linear forms vanishing at the respective values. -/
theorem distinct_rational_values_excluded (p d : A) (z : Ambient)
    (frac : embedChart (coefficient d)*z = embedChart (coefficient p))
    (a b c e : ℚ) (distinct : b*c ≠ a*e)
    (k l : LineField) (hk : k ≠ 0) (hl : l ≠ 0)
    (pu : boundaryValue 0 p = (a : LineField)*k) (du : boundaryValue 0 d = (b : LineField)*k)
    (pv : boundaryValue (2/(3*lineQ)) p = (c : LineField)*l)
    (dv : boundaryValue (2/(3*lineQ)) d = (e : LineField)*l)
    (P Q : longitudinal) (br : Q*P-P*Q = 1) :
    z ∉ generatedOverParameter (embedChart P) (embedChart Q) := by
  let v := 2/(3*lineQ)
  let L (s t : ℚ) := MvPolynomial.C s*p - MvPolynomial.C t*d
  let n := L e c
  let m := L b a
  have atU (s t : ℚ) : boundaryValue 0 (L s t) = ((s*a-t*b : ℚ) : LineField)*k := by
    simp only [L,map_sub,map_mul,value_constant,pu,du,Rat.cast_sub,Rat.cast_mul]; ring
  have atV (s t : ℚ) : boundaryValue v (L s t) = ((s*c-t*e : ℚ) : LineField)*l := by
    change boundaryValue (2/(3*lineQ)) (L s t) = _
    simp only [L,map_sub,map_mul,value_constant,pv,dv,Rat.cast_sub,Rat.cast_mul]; ring
  let : CharZero BasePolys := charZero_of_injective_ringHom (MvPolynomial.C_injective (R := ℚ) (σ := Fin 1))
  let : CharZero LineField := charZero_of_injective_algebraMap (IsFractionRing.injective BasePolys LineField)
  have nu : boundaryValue 0 n ≠ 0 := by
    rw [atU]; apply mul_ne_zero _ hk
    exact_mod_cast sub_ne_zero.mpr (by simpa [mul_comm] using Ne.symm distinct : e*a ≠ c*b)
  have mv : boundaryValue v m ≠ 0 := by
    rw [atV]; exact mul_ne_zero (by exact_mod_cast sub_ne_zero.mpr distinct) hl
  have nv : boundaryValue v n = 0 := by rw [atV]; simp [mul_comm e c]
  have mu : boundaryValue 0 m = 0 := by rw [atU]; simp [mul_comm a b]
  have nn : n ≠ 0 := fun h => nu (by rw [h,map_zero])
  have mm : m ≠ 0 := fun h => mv (by rw [h,map_zero])
  have regular (S : A) (u : LineField) (h : boundaryValue u S ≠ 0) : linePolynomial S ≠ 0 := by
    intro eqn
    exact h (show (linePolynomial S).eval u = 0 by rw [eqn,eval_zero])
  let C' := pos.comp MvPolynomial.C
  let T (s t : ℚ) := C' s*z-C' t
  have scalar (s t : ℚ) : pos (L s t) = pos d*T s t := by
    have comm (h : ℚ) : Commute (pos d) (C' h) := (Commute.all d (MvPolynomial.C h)).map pos
    change pos (MvPolynomial.C s*p-MvPolynomial.C t*d) = pos d*(C' s*z-C' t)
    rw [map_sub,map_mul,map_mul,mul_sub,← mul_assoc,(comm s).eq,mul_assoc]
    change pos (MvPolynomial.C s)*pos p - pos (MvPolynomial.C t)*pos d =
      C' s*(pos d*z) - pos d*C' t
    rw [show pos d*z=pos p from frac,(comm t).eq]; rfl
  have denom : T b a ≠ 0 := by
    intro hz
    apply mm
    apply pos_injective
    rw [map_zero,show pos m = pos d*T b a from scalar b a,hz,mul_zero]
  let w := (T b a)⁻¹*T e c
  have cleared : pos m*w = pos n := by
    rw [show pos m = pos d*T b a from scalar b a,show pos n = pos d*T e c from scalar e c]
    simp [w, mul_assoc,denom,← mul_assoc (T b a) (T b a)⁻¹]
  intro mem
  let F := generatedOverParameter (embedChart P) (embedChart Q)
  have ct (s : ℚ) : C' s ∈ F := by rw [eq_ratCast C']; exact SubfieldClass.ratCast_mem F s
  have member (s t : ℚ) : T s t ∈ F := F.sub_mem (F.mul_mem (ct s) mem) (ct t)
  have balance := regular_pair_requires_line_balance (RingHom.id LineField) P Q br n m nn mm w cleared
    (F.mul_mem (F.inv_mem (member b a)) (member e c))
  simp only [Polynomial.map_id,RingHom.id_apply,fractionOrder] at balance
  change (rootMultiplicity 0 (linePolynomial n) : ℤ) - rootMultiplicity 0 (linePolynomial m) =
    (rootMultiplicity v (linePolynomial n) : ℤ) - rootMultiplicity v (linePolynomial m) at balance
  rw [rootMultiplicity_eq_zero (show ¬(linePolynomial n).IsRoot 0 from nu),
      rootMultiplicity_eq_zero (show ¬(linePolynomial m).IsRoot v from mv)] at balance
  have h := (rootMultiplicity_pos (regular n 0 nu)).mpr (show (linePolynomial n).IsRoot v from nv)
  omega

end
end CubicComponentBalance.Chart
