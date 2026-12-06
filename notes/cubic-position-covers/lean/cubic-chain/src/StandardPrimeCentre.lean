import SamePairWords
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.MvPolynomial.Equiv

namespace BirationalBridge
open Polynomial AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreDivision
noncomputable section
variable {R : Type*} [CommRing R]

private def planeAsPolys (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →+* R[X][X] :=
  (mapRingHom (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingEquiv.toRingHom).comp
    ((MvPolynomial.finSuccEquiv R 1).toRingEquiv.toRingHom.comp
      (MvPolynomial.renameEquiv R (Equiv.swap (0:Fin 2) 1)).toRingEquiv.toRingHom)

private theorem planeAsPolys_C (a : R) : planeAsPolys R (MvPolynomial.C a)=C (C a) := by
  simp [planeAsPolys,MvPolynomial.finSuccEquiv_apply,MvPolynomial.uniqueAlgEquiv_apply]

private theorem planeAsPolys_X0 : planeAsPolys R (MvPolynomial.X 0)=C (X : R[X]) := by
  change ((MvPolynomial.finSuccEquiv R 1) (MvPolynomial.rename (Equiv.swap (0:Fin 2) 1)
    (MvPolynomial.X 0))).map _=_
  rw [MvPolynomial.rename_X,Equiv.swap_apply_left]
  change ((MvPolynomial.finSuccEquiv R 1) (MvPolynomial.X (0:Fin 1).succ)).map _=_
  rw [MvPolynomial.finSuccEquiv_X_succ,map_C]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

private theorem planeAsPolys_X1 : planeAsPolys R (MvPolynomial.X 1)=X := by
  change ((MvPolynomial.finSuccEquiv R 1) (MvPolynomial.rename (Equiv.swap (0:Fin 2) 1)
    (MvPolynomial.X 1))).map _=_
  rw [MvPolynomial.rename_X,Equiv.swap_apply_right,MvPolynomial.finSuccEquiv_X_zero,map_X]

private def expandInner (R : Type*) [CommRing R] (p : ℕ) : R[X] →+* IntegralWeyl R :=
  (normalCoefficient (polyDeriv R)).comp (expand R p).toRingHom

private theorem expanded_commutes (p : ℕ) [CharP R p] (q : R[X]) :
    Commute (expandInner R p q) (normalVariable (polyDeriv R)) := by
  have h := normalVariable_mul_coefficient (polyDeriv R) (expand R p q)
  change _=_+normalCoefficient _ (derivative (expand R p q)) at h
  have van : derivative (expand R p q)=0 := by
    rw [derivative_expand,← C_eq_natCast,CharP.cast_eq_zero R p,map_zero,zero_mul,mul_zero]
  rw [van,map_zero,add_zero] at h
  exact h.symm

private def expandedOperator (R : Type*) [CommRing R] (p : ℕ) [CharP R p] :
    R[X][X] →+* IntegralWeyl R := eval₂RingHom' (expandInner R p) ((normalVariable (polyDeriv R))^p)
      (fun a => (expanded_commutes p a).pow_right p)

private theorem expanded_normal (p : ℕ) [CharP R p] (q : R[X][X]) :
    expandedOperator R p q = normalForm (polyDeriv R)
      (expand R[X] p (q.map (expand R p).toRingHom)) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,Polynomial.map_add,map_add,normalForm_add,ha,hb]
  | monomial n a =>
    change (monomial n a).eval₂ _ _=_
    rw [eval₂_monomial,map_monomial,expand_monomial,normalForm_monomial,pow_mul]
    rw [← pow_mul,Nat.mul_comm p n,pow_mul]
    rfl

def standardCentre (R : Type*) [CommRing R] (p : ℕ) [CharP R p] :
    MvPolynomial (Fin 2) R →+* IntegralWeyl R :=
  (expandedOperator R p).comp (planeAsPolys R)

theorem standardCentre_injective (p : ℕ) [CharP R p] (pos : 0<p) :
    Function.Injective (standardCentre R p) := by
  intro a b h
  change expandedOperator R p (planeAsPolys R a)=expandedOperator R p (planeAsPolys R b) at h
  rw [expanded_normal,expanded_normal] at h
  have base := Polynomial.map_injective (expand R p).toRingHom (expand_injective pos)
    (expand_injective pos (normalForm_injective _ h))
  exact (MvPolynomial.renameEquiv R (Equiv.swap (0:Fin 2) 1)).injective
    ((MvPolynomial.finSuccEquiv R 1).injective (Polynomial.map_injective _
      (MvPolynomial.uniqueAlgEquiv R (Fin 1)).injective base))

theorem standardCentre_coeff (p : ℕ) [CharP R p] (s : R) :
    standardCentre R p (MvPolynomial.C s)=scalarLetter R s := by
  change expandedOperator R p (planeAsPolys R (MvPolynomial.C s))=_
  rw [planeAsPolys_C]
  change (C (C s)).eval₂ _ _=_
  rw [eval₂_C]
  change normalCoefficient _ (expand R p (C s))=_
  rw [expand_C]; rfl

theorem standardCentre_coord (p : ℕ) [CharP R p] (j : Fin 2) :
    standardCentre R p (MvPolynomial.X j)=(ordinaryLetters R j)^p := by
  fin_cases j
  · change expandedOperator R p (planeAsPolys R (MvPolynomial.X 0))=_
    rw [planeAsPolys_X0]
    change (C X).eval₂ _ _=_
    rw [eval₂_C]
    change normalCoefficient _ (expand R p X)=_
    rw [expand_X,map_pow]; rfl
  · change expandedOperator R p (planeAsPolys R (MvPolynomial.X 1))=_
    rw [planeAsPolys_X1]
    exact eval₂_X ..

end
end BirationalBridge

#print axioms BirationalBridge.standardCentre_injective
#print axioms BirationalBridge.standardCentre_coord
