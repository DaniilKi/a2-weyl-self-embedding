import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic

namespace BirationalBridge
open Finset
noncomputable section

/-- If a reduced rational function is regular after flat pullback,
its denominator pulls back to a unit. No faithful flatness is assumed. -/
theorem denominator_unit {R B : Type*} [CommRing R] [CommRing B] [DecompositionMonoid R]
    (f : R →+* B) (flat : f.Flat) {a b : R} (reduced : IsRelPrime b a)
    {x : B} (eqn : f a = f b * x) : IsUnit (f b) := by
  classical
  let := f.toAlgebra
  let : Module.Flat R B := flat
  let coeff : Fin 2 → R := ![a, -b]
  let terms : Fin 2 → B := ![1, x]
  have rel : ∑ i, coeff i • terms i = 0 := by
    simp only [Fin.sum_univ_two, coeff, terms, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.smul_def]
    change f a * 1 + f (-b) * x = 0
    rw [map_neg, mul_one, neg_mul, ← eqn, add_neg_cancel]
  obtain ⟨n, h, y, repr, kernel⟩ :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R) (M := B) (f := coeff) (x := terms) rel
  have divides (j : Fin n) : b ∣ h 0 j := by
    have e := kernel j
    simp only [Fin.sum_univ_two, coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_mul] at e
    exact reduced.dvd_of_dvd_mul_left ⟨h 1 j, eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using e)⟩
  choose t ht using divides
  have unitEq : 1 = f b * ∑ j, f (t j) * y j := by
    calc (1 : B) = ∑ j, h 0 j • y j := repr 0
         _ = _ := by
           simp only [ht, Algebra.smul_def, Finset.mul_sum]
           change (∑ j, f (b*t j) * y j) = _
           simp only [map_mul,mul_assoc]
  exact isUnit_iff_dvd_one.mpr ⟨_,unitEq⟩

/-- The birational flat polynomial-centre step in any characteristic.
Only one right-denominator certificate is needed for each target element. -/
theorem flat_polynomial_surjective {K ι κ : Type*} [Field K]
    (f : MvPolynomial ι K →ₐ[K] MvPolynomial κ K) (inj : Function.Injective f)
    (flat : f.toRingHom.Flat)
    (rat : ∀ x, ∃ a b, b ≠ 0 ∧ f a = f b * x) : Function.Surjective f := by
  classical
  intro x
  obtain ⟨a,b,hb,eqn⟩ := rat x
  obtain ⟨u,v,c,rel,cu,cv⟩ := UniqueFactorizationMonoid.exists_reduced_factors' a b hb
  have hc : c ≠ 0 := fun z => hb (by simpa [z] using cv.symm)
  have fc : f c ≠ 0 := fun z => hc (inj (z.trans f.map_zero.symm))
  rw [← cu, ← cv, map_mul, map_mul, mul_assoc] at eqn
  have eqv := mul_left_cancel₀ fc eqn
  have unit := denominator_unit f.toRingHom flat rel.symm eqv
  obtain ⟨d, hd, h⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp unit
  have fv : f v = MvPolynomial.C d := h
  have dc : d ≠ 0 := isUnit_iff_ne_zero.mp hd
  refine ⟨MvPolynomial.C d⁻¹ * u, ?_⟩
  rw [map_mul, show f (MvPolynomial.C d⁻¹) = MvPolynomial.C d⁻¹ from f.commutes _, eqv, fv,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ dc, map_one, one_mul]

end
end BirationalBridge

#print axioms BirationalBridge.denominator_unit
#print axioms BirationalBridge.flat_polynomial_surjective
