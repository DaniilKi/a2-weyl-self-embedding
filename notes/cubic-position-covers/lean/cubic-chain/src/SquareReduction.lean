import SpreadRows
import Mathlib.RingTheory.Ideal.Quotient.Defs

namespace BirationalBridge
open Polynomial AlgebraicAnalysis.OreAssociativity
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

private theorem poly_kernel (p : ℕ) (f : R →+* S)
    (ker : ∀ a, f a=0 → ∃ r, a=(p:R)*r) (q : R[X]) (h : q.map f=0) :
    ∃ r, q=(p:R[X])*r := by
  have div : C (p:R) ∣ q := (C_dvd_iff_dvd_coeff _ _).mpr (fun j =>
    ker _ (by rw [← coeff_map,h,coeff_zero]))
  obtain ⟨r,hr⟩ := div
  exact ⟨r,by simpa only [map_natCast] using hr⟩

private theorem poly_ann (p : ℕ) (f : R →+* S)
    (ann : ∀ a, (p:R)*a=0 → f a=0) (q : R[X]) (h : (p:R[X])*q=0) :
    q.map f=0 := by
  rw [← map_natCast (C : R →+* R[X])] at h
  ext j
  rw [coeff_map,coeff_zero]
  exact ann _ (by simpa only [coeff_C_mul,coeff_zero] using congrArg (fun t : R[X] => t.coeff j) h)

private theorem normal_nsmul (p : ℕ) (q : R[X][X]) :
    (p:IntegralWeyl R)*normalForm (polyDeriv R) q=normalForm (polyDeriv R) ((p:R[X][X])*q) := by
  rw [← nsmul_eq_mul,← nsmul_eq_mul]
  exact (map_nsmul (normalFormAddEquiv (polyDeriv R)) p q).symm

/-- The two scalar division-by-p conditions lift coefficientwise to the
actual noncommutative polynomial differential-operator algebra. -/
theorem weyl_reduction_exact (p : ℕ) (f : R →+* S)
    (ker : ∀ a, f a=0 → ∃ r, a=(p:R)*r) (ann : ∀ a, (p:R)*a=0 → f a=0) :
    (∀ w, changeCoeffs f w=0 → ∃ v, w=(p:IntegralWeyl R)*v) ∧
    (∀ w, (p:IntegralWeyl R)*w=0 → changeCoeffs f w=0) := by
  constructor
  · intro w eq
    obtain ⟨q,rfl⟩ := normalForm_surjective (polyDeriv R) w
    rw [changeCoeffs_normal,← normalForm_zero (polyDeriv S)] at eq
    obtain ⟨r,hr⟩ := poly_kernel p (mapRingHom f) (poly_kernel p f ker) q (normalForm_injective _ eq)
    exact ⟨normalForm _ r,by rw [normal_nsmul,hr]⟩
  · intro w eq
    obtain ⟨q,rfl⟩ := normalForm_surjective (polyDeriv R) w
    rw [normal_nsmul,← normalForm_zero (polyDeriv R)] at eq
    rw [changeCoeffs_normal,poly_ann p (mapRingHom f) (poly_ann p f ann) q (normalForm_injective _ eq),
      normalForm_zero]

/-- The ordinary reduction R/(p²) → R/(p) of a characteristic-zero
domain, before evaluation at a residue point, has precisely the exactness
properties in the divided-bracket theorem. -/
theorem square_reduction (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (p : ℕ) (pp : p≠0) :
    let I : Ideal R := Ideal.span {(p:R)^2}
    let J : Ideal R := Ideal.span {(p:R)}
    ∃ f : (R ⧸ I) →+* (R ⧸ J), (∀ r, f (Ideal.Quotient.mk I r)=Ideal.Quotient.mk J r) ∧
      ((p:IntegralWeyl (R ⧸ I))^2=0) ∧ (∀ w, changeCoeffs f w=0 → ∃ v, w=(p:IntegralWeyl (R ⧸ I))*v) ∧
      (∀ w, (p:IntegralWeyl (R ⧸ I))*w=0 → changeCoeffs f w=0) := by
  intro I J
  have le : I≤J := (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr
    (by rw [pow_two]; exact dvd_mul_right _ _))
  let f := Ideal.Quotient.factor le
  refine ⟨f,Ideal.Quotient.factor_mk le,?_,weyl_reduction_exact p f ?_ ?_⟩
  · have nilp : (p:R ⧸ I)^2=0 := by
      rw [← map_natCast (Ideal.Quotient.mk I),← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    let scalar := (normalCoefficient (polyDeriv (R ⧸ I))).comp C
    simpa only [map_pow,map_natCast,map_zero] using congrArg scalar nilp
  · intro a e
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk J r=0 at e
    obtain ⟨b,h⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e)
    exact ⟨Ideal.Quotient.mk I b,by rw [h,map_mul,map_natCast]⟩
  · intro a e
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← map_natCast (Ideal.Quotient.mk I),← map_mul] at e
    obtain ⟨b,h⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp e)
    have pr : (p:R)≠0 := by exact_mod_cast pp
    change (p:R)*r=(p:R)^2*b at h
    rw [pow_two,mul_assoc] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨b,mul_left_cancel₀ pr h⟩)

end
end BirationalBridge

#print axioms BirationalBridge.square_reduction
