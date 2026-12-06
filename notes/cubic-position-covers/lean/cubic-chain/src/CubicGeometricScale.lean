import CubicPositionCharts
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace CubicComponentBalance.Chart.SourceGerm
open PowerSeries CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def lin (s : K) : PowerSeries K := C s*X
private theorem lin_sub (s : K) : HasSubst (lin s) :=
  HasSubst.of_constantCoeff_zero' (by simp [lin])
private theorem lin_apply (s : K) (U : PowerSeries K) (hu : HasSubst U) :
    (lin s).subst U = C s*U := by rw [lin,subst_mul hu,subst_C,subst_X hu]; rfl

private theorem sub_comp {U V : PowerSeries K} (hu : HasSubst U) (hv : HasSubst V) : HasSubst (U.subst V) := by
  rw [← coe_substAlgHom hv]
  exact hu.comp hv

def scaleSource (c : SourceGerm K) (s : K) (ns : s ≠ 0) : SourceGerm K where
  r := c.r
  generic := c.generic
  a := c.a
  interior := c.interior
  S := (lin s⁻¹).subst c.S
  T := c.T.subst (lin s)
  hs := sub_comp (lin_sub _) c.hs
  ht := sub_comp c.ht (lin_sub _)
  st := by
    rw [← subst_comp_subst_apply c.ht (lin_sub s),subst_comp_subst_apply c.hs c.ht,c.st,X_subst,lin_apply s⁻¹ _ (lin_sub s)]
    rw [lin,← mul_assoc,← C.map_mul,inv_mul_cancel₀ ns,map_one,one_mul]
  ts := by
    rw [subst_comp_subst_apply (lin_sub s) (sub_comp (lin_sub _) c.hs),← subst_comp_subst_apply (lin_sub s⁻¹) c.hs,
      lin_apply s _ (lin_sub s⁻¹),lin,← mul_assoc,← C.map_mul,mul_inv_cancel₀ ns,map_one,one_mul,subst_X c.hs,c.ts]

private theorem rescale_inj (s : K) (ns : s ≠ 0) : Function.Injective (rescale s : PowerSeries K →+* PowerSeries K) := by
  intro x y H
  have e := congrArg (rescale s⁻¹) H
  simpa [rescale_rescale,ns] using e

def scaleFraction (s : K) (ns : s ≠ 0) : Meromorphic K →+* Meromorphic K :=
  IsFractionRing.lift (g := (series K).comp (rescale s)) ((IsFractionRing.injective (PowerSeries K) (Meromorphic K)).comp (rescale_inj s ns))

theorem scaleFraction_series (s : K) (ns : s ≠ 0) (f : PowerSeries K) :
    scaleFraction s ns (series K f) = series K (rescale s f) :=
  IsFractionRing.lift_algebraMap (g := (series K).comp (rescale s)) _ f

private theorem scaled_subst (c : SourceGerm K) (s : K) (ns : s ≠ 0) (f : PowerSeries K) :
    f.subst (c.scaleSource s ns).T = rescale s (f.subst c.T) := by
  rw [rescale_eq_subst]
  change f.subst (c.T.subst (lin s)) = _
  rw [← subst_comp_subst_apply c.ht (lin_sub s)]
  congr 1
  exact (Algebra.smul_def s X).symm

theorem scaled_position (c : SourceGerm K) (s : K) (ns : s ≠ 0) (u : positionField) :
    let d := c.scaleSource s ns
    meromorphicGerm d.onRegular d.onRegular_injective u =
      scaleFraction s ns (meromorphicGerm c.onRegular c.onRegular_injective u) := by
  intro d
  rw [d.rational_position_germ,c.rational_position_germ,map_div₀,scaleFraction_series,scaleFraction_series]
  change series K ((germ c.a _).subst (c.scaleSource s ns).T) /
    series K ((germ c.a _).subst (c.scaleSource s ns).T) = _
  rw [scaled_subst,scaled_subst]; rfl

private theorem rescale_C (s a : K) : rescale s (C a) = C a := by
  rw [rescale_eq_subst,subst_C]; rfl

/-- A geometric source-coordinate change absorbs the leading unit k. -/
theorem absorb_point_scale [IsAlgClosed K] (c : SourceGerm K) (e : ℕ) (he : e ≠ 0) (k : K) (hk : k ≠ 0) :
    ∃ (d : SourceGerm K) (φ : Meromorphic K →+* Meromorphic K), d.r=c.r ∧ d.a=c.a ∧
      (∀ u, meromorphicGerm d.onRegular d.onRegular_injective u =
        φ (meromorphicGerm c.onRegular c.onRegular_injective u)) ∧
      (∀ b : K, φ (series K (C b)) = series K (C b)) ∧
      φ (series K (C k*X^e)) = uniformizer K^e := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq k⁻¹ (Nat.pos_of_ne_zero he)
  have ns : s ≠ 0 := by intro z; rw [z,zero_pow he] at hs; exact inv_ne_zero hk hs.symm
  refine ⟨c.scaleSource s ns,scaleFraction s ns,rfl,rfl,c.scaled_position s ns,?_,?_⟩
  · intro b; rw [scaleFraction_series,rescale_C]
  · rw [scaleFraction_series,map_mul,map_pow,rescale_C,rescale_X,mul_pow,← map_pow C,hs,
        ← mul_assoc,← C.map_mul,mul_inv_cancel₀ hk,map_one,one_mul,map_pow]

end
end CubicComponentBalance.Chart.SourceGerm

