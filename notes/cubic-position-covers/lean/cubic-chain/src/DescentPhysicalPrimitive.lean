import CubicProjectiveValues
import CubicCyclicMark
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.MvPolynomial
import Mathlib.RingTheory.Polynomial.Content

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart
noncomputable section

/-- A primitive polynomial in the physical variable survives reduction of
its integral parameter coefficients at r=0. -/
theorem primitive_residue_ne_zero (F : Polynomial (Polynomial ℚ)) (prim : F.IsPrimitive) :
    F.map (evalRingHom (0 : ℚ)) ≠ 0 := by
  intro zero
  apply Polynomial.not_isUnit_X (R := ℚ)
  apply prim
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply X_dvd_iff.mpr
  have hi := congrArg (fun p : Polynomial ℚ => p.coeff i) zero
  rw [coeff_zero_eq_eval_zero]
  simp only [coeff_map,coeff_zero] at hi
  exact hi

/-- A nonzero rational polynomial cannot vanish at the physical position
on the generic y=0 component. -/
theorem surviving_position_transcendental :
    Transcendental ℚ (2/(3*lineQ)) := by
  have qtrans : Transcendental ℚ lineQ :=
    (transcendental_algebraMap_iff (IsFractionRing.injective BasePolys LineField)).2
      (MvPolynomial.transcendental_X ℚ (0 : Fin 1))
  let : CharZero BasePolys := charZero_of_injective_ringHom (MvPolynomial.C_injective (R := ℚ) (σ := Fin 1))
  let : CharZero LineField := charZero_of_injective_algebraMap (IsFractionRing.injective BasePolys LineField)
  have qn : lineQ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BasePolys LineField)).mpr
    (MvPolynomial.X_ne_zero (0 : Fin 1))
  intro alg
  let L := algebraicClosure ℚ LineField
  have v : 2/(3*lineQ) ∈ L := mem_algebraicClosure_iff.mpr alg
  have c2 : (2 : LineField) ∈ L := by exact_mod_cast L.natCast_mem 2
  have c3 : (3 : LineField) ∈ L := by exact_mod_cast L.natCast_mem 3
  have rev := L.div_mem (L.div_mem c2 c3) v
  have id : (2/3 : LineField)/(2/(3*lineQ))=lineQ := by field_simp
  exact qtrans (mem_algebraicClosure_iff.mp (id ▸ rev))

private def integralParameters : Polynomial ℚ →+* A :=
  eval₂RingHom MvPolynomial.C (x*y)

/-- Realization of an integral two-variable expression in the original chart. -/
def physicalPolynomial : Polynomial (Polynomial ℚ) →+* A := eval₂RingHom integralParameters x

private theorem physical_boundary (a : LineField) (hx : boundaryValue a x=a)
    (hr : boundaryValue a (x*y)=0) (F : Polynomial (Polynomial ℚ)) :
    boundaryValue a (physicalPolynomial F)=aeval a (F.map (evalRingHom (0 : ℚ))) := by
  let b := boundaryValue a
  let scalar := (algebraMap ℚ LineField).comp (evalRingHom (0 : ℚ))
  have inner : b.comp integralParameters=scalar := by
    apply Polynomial.ringHom_ext
    · intro t
      exact DFunLike.congr_fun (Subsingleton.elim ((b.comp integralParameters).comp C) (scalar.comp C)) t
    · simpa [integralParameters,b,scalar] using hr
  let out := (aeval a).toRingHom.comp (Polynomial.mapRingHom (evalRingHom (0 : ℚ)))
  have eqn : b.comp physicalPolynomial=out := by
    apply Polynomial.ringHom_ext
    · intro f
      simpa [physicalPolynomial,out,scalar] using DFunLike.congr_fun inner f
    · simpa [physicalPolynomial,b,out] using hx
  exact DFunLike.congr_fun eqn F

/-- The actual chart polynomial with primitive parameter coefficients and
zero constant term has unequal component orders, and is excluded for every
regular unit pair. -/
theorem primitive_physical_polynomial_excluded (F : Polynomial (Polynomial ℚ))
    (prim : F.IsPrimitive) (atZero : F.coeff 0=0)
    (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    embedChart (coefficient (physicalPolynomial F)) ∉
      generatedOverParameter (embedChart P) (embedChart Q) := by
  let : CharZero BasePolys := charZero_of_injective_ringHom (MvPolynomial.C_injective (R := ℚ) (σ := Fin 1))
  let : CharZero LineField := charZero_of_injective_algebraMap (IsFractionRing.injective BasePolys LineField)
  let v := 2/(3*lineQ)
  let W := physicalPolynomial F
  have hx (a : LineField) : boundaryValue a x=a := by
    simp [boundaryValue,lineCoordinate,x,MvPolynomial.finSuccEquiv_X_zero]
  have hq (a : LineField) : boundaryValue a q=lineQ := by
    change ((((MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ (0 : Fin 1))))).map _).eval a)=_
    rw [MvPolynomial.finSuccEquiv_X_succ,map_C,eval_C]
    rfl
  have rv : boundaryValue v (x*y)=0 := by
    simp only [y,map_mul,map_sub,map_ofNat,hx,hq]
    have qn : lineQ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BasePolys LineField)).mpr
      (MvPolynomial.X_ne_zero (0 : Fin 1))
    dsimp [v]
    field_simp
    <;> ring
  have z0 : boundaryValue 0 W=0 := by
    rw [show W=physicalPolynomial F from rfl,
      physical_boundary 0 (hx _) (by rw [map_mul,hx,zero_mul])]
    have any (f : ℚ →+* LineField) : (F.map (evalRingHom (0 : ℚ))).eval₂ f 0=0 := by
      have cut := eval₂_at_apply (p := F.map (evalRingHom (0 : ℚ))) f (0 : ℚ)
      rw [map_zero] at cut
      rw [cut,← coeff_zero_eq_eval_zero,coeff_map,atZero,map_zero,map_zero]
    exact any _
  have zv : boundaryValue v W ≠ 0 := by
    rw [show W=physicalPolynomial F from rfl,physical_boundary v (hx v) rv]
    exact fun h => primitive_residue_ne_zero F prim ((transcendental_iff.mp surviving_position_transcendental) _ h)
  have wn : W ≠ 0 := fun h => zv (h ▸ map_zero _)
  have lp : linePolynomial W ≠ 0 := fun h => zv
    (show (linePolynomial W).eval v=0 by rw [h,eval_zero])
  intro member
  have eqn := regular_pair_requires_line_balance (RingHom.id LineField) P Q unit W 1 wn one_ne_zero _
    (by simp [W]) member
  have one (a : LineField) : rootMultiplicity a (1 : Polynomial LineField)=0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot])
  simp only [Polynomial.map_id,RingHom.id_apply,fractionOrder,
    show linePolynomial (1 : A)=1 by simp [linePolynomial],one,Nat.cast_zero,sub_zero] at eqn
  have pos := (rootMultiplicity_pos lp).mpr (show (linePolynomial W).IsRoot 0 from z0)
  have zero := rootMultiplicity_eq_zero (show ¬(linePolynomial W).IsRoot v from zv)
  change (rootMultiplicity 0 (linePolynomial W) : ℤ)=rootMultiplicity v (linePolynomial W) at eqn
  omega

#print axioms primitive_residue_ne_zero
#print axioms surviving_position_transcendental
#print axioms primitive_physical_polynomial_excluded
end
end CubicDescentAssembly
