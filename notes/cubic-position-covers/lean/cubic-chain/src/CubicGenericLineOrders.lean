import CubicComponentOrders
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Algebra.Polynomial.RingDivision

namespace CubicComponentBalance.Chart
open Polynomial MvPolynomial
noncomputable section

abbrev BasePolys := MvPolynomial (Fin 1) ℚ
abbrev LineField := FractionRing BasePolys

def lineCoordinate : A ≃ₐ[ℚ] Polynomial BasePolys := finSuccEquiv ℚ 1

def linePolynomial (p : A) : Polynomial LineField :=
  (lineCoordinate p).map (algebraMap BasePolys LineField)

def lineQ : LineField := algebraMap BasePolys LineField (MvPolynomial.X 0)

private theorem line_order (p f : A) (hp : p ≠ 0) (hf : Prime f) (t : LineField)
    (primitive : (lineCoordinate f).IsPrimitive)
    (assoc : Associated (linePolynomial f) (Polynomial.X - Polynomial.C t)) :
    multiplicity f p = (linePolynomial p).rootMultiplicity t := by
  classical
  let := UniqueFactorizationMonoid.strongNormalizationMonoid (α := BasePolys)
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid BasePolys
  have finite := FiniteMultiplicity.of_prime_left hf hp
  have nonzero : linePolynomial p ≠ 0 := by
    intro h
    have inj := Polynomial.map_injective _ (IsFractionRing.injective BasePolys LineField)
    have he : lineCoordinate p = 0 := inj (h.trans (Polynomial.map_zero _).symm)
    exact hp (lineCoordinate.injective (he.trans lineCoordinate.map_zero.symm))
  have powers (n : ℕ) : ((lineCoordinate f)^n).IsPrimitive := by
    induction n with
    | zero => simp
    | succ n ih => simpa [pow_succ] using ih.mul primitive
  have test (n : ℕ) : n ≤ multiplicity f p ↔ n ≤ (linePolynomial p).rootMultiplicity t := by
    rw [← finite.pow_dvd_iff_le_multiplicity, le_rootMultiplicity_iff nonzero]
    have eq1 : f^n ∣ p ↔ (lineCoordinate f)^n ∣ lineCoordinate p := by
      constructor
      · rintro ⟨g,h⟩; exact ⟨lineCoordinate g,by rw [h,map_mul,map_pow]⟩
      · rintro ⟨g,h⟩; exact ⟨lineCoordinate.symm g,by apply lineCoordinate.injective; simpa using h⟩
    rw [eq1,(powers n).dvd_iff_fraction_map_dvd_fraction_map LineField,Polynomial.map_pow]
    exact assoc.pow_pow.dvd_iff_dvd_left
  exact Nat.le_antisymm ((test _).mp le_rfl) ((test _).mpr le_rfl)

theorem line_x_order (p : A) (hp : p ≠ 0) :
    multiplicity x p = (linePolynomial p).rootMultiplicity 0 := by
  apply line_order p x hp prime_x
  · simpa [lineCoordinate,x,finSuccEquiv_X_zero] using (Polynomial.monic_X : (Polynomial.X : Polynomial BasePolys).Monic).isPrimitive
  · simp [linePolynomial,lineCoordinate,x,finSuccEquiv_X_zero]

private theorem line_y_shape : lineCoordinate y =
    2 - Polynomial.C (3*MvPolynomial.X (0 : Fin 1)) * Polynomial.X := by
  change (finSuccEquiv ℚ 1) (2 - 3*MvPolynomial.X 0*MvPolynomial.X (Fin.succ (0 : Fin 1))) = _
  simp only [map_sub,map_ofNat,map_mul,finSuccEquiv_X_zero,finSuccEquiv_X_succ]
  ring

theorem line_y_order (p : A) (hp : p ≠ 0) :
    multiplicity y p = (linePolynomial p).rootMultiplicity (2/(3*lineQ)) := by
  apply line_order p y hp prime_y
  · rw [line_y_shape]
    intro c hc
    have h := map_dvd (Polynomial.evalRingHom (0 : BasePolys)) hc
    have hd : c ∣ (2 : BasePolys) := by simpa using h
    apply isUnit_of_dvd_unit hd
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map (MvPolynomial.C : ℚ →+* BasePolys)
  · let : CharZero BasePolys := charZero_of_injective_ringHom (MvPolynomial.C_injective (R := ℚ) (σ := Fin 1))
    let : CharZero LineField := charZero_of_injective_algebraMap (IsFractionRing.injective BasePolys LineField)
    have nq : lineQ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (MvPolynomial.X_ne_zero _)
    let b := 2/(3*lineQ)
    have scale : (-(3*lineQ)) * b = -2 := by dsimp [b]; field_simp <;> ring
    have shape : linePolynomial y = Polynomial.C (-(3*lineQ)) * (Polynomial.X - Polynomial.C b) := by
      unfold linePolynomial
      rw [line_y_shape]
      simp only [Polynomial.map_sub,Polynomial.map_ofNat,Polynomial.map_mul,Polynomial.map_C,
        Polynomial.map_X,map_mul,map_ofNat, mul_sub,← Polynomial.C_mul,scale]
      simp [lineQ,map_ofNat]; ring
    rw [shape]
    apply associated_unit_mul_left
    exact (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero (by norm_num) nq))).map Polynomial.C

end
end CubicComponentBalance.Chart
