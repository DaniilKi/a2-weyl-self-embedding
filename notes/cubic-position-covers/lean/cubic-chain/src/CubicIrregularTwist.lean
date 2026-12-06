import CubicIrregularNormalization

namespace CubicScaledOre
open AlgebraicAnalysis.OreAssociativity PowerSeries
noncomputable section
variable {K : Type*} [Field K]

@[simp] theorem affine_cf (m : ℕ) (w : K) (B f : PowerSeries K) :
    affineMap m w B (cf m f) = cf m (rescale w f) := oreLift_coefficient ..

@[simp] theorem affine_Z (m : ℕ) (w : K) (B : PowerSeries K) :
    affineMap m w B (Z K m) = cf m (C (w^m))*Z K m + cf m B := oreLift_variable ..

private theorem rescale_C' (w k : K) : rescale w (C k) = C k := by
  ext n
  rw [coeff_rescale,coeff_C]
  split_ifs with h
  · subst n; simp
  · simp

theorem affine_comp (m : ℕ) (u w : K) (A B : PowerSeries K) :
    (affineMap m u A).comp (affineMap m w B) =
      affineMap m (w*u) (C (w^m)*A + rescale u B) := by
  apply oreLift_unique
  · intro f
    change affineMap m u A (affineMap m w B (cf m f)) = cf m (rescale (w*u) f)
    rw [affine_cf,affine_cf,rescale_rescale]
  · change affineMap m u A (affineMap m w B (Z K m)) =
      cf m (C ((w*u)^m))*Z K m + cf m (C (w^m)*A + rescale u B)
    rw [affine_Z,map_add,map_mul,affine_cf,rescale_C',affine_Z,affine_cf,mul_add,
      ← mul_assoc,← map_mul,← map_mul,mul_pow,map_add,map_mul (cf m)]
    abel

/-- Translation of momentum by a Laurent form z^(-m-1) B(z) becomes
ordinary translation of Z by B. Conjugating the coordinate rotation by
this translation computes every term of the transformed operator. -/
theorem twisted_rotation (m : ℕ) (w : K) (B : PowerSeries K) :
    (affineMap m 1 (-B)).comp ((affineMap m w 0).comp (affineMap m 1 B)) =
    affineMap m w (rescale w B - C (w^m)*B) := by
  rw [affine_comp,affine_comp]
  simp [sub_eq_add_neg,add_comm]

set_option maxHeartbeats 800000 in
theorem leading_order_of_twisted_rotation (a : ℕ → PowerSeries K) (j m e : ℕ)
    (hm : m ≠ 0) (he : e ≠ 0) (top : a j ≠ 0) (w v : K) (hw : w ≠ 0) (hv : v ≠ 0)
    (period : IsPrimitiveRoot (w^m) e) (B : PowerSeries K) (pole : constantCoeff B ≠ 0)
    (invariant : affineMap m 1 (-B) (affineMap m w 0 (affineMap m 1 B (clear a j m))) =
      cf m (C v)*clear a j m) :
    ((m+1)*(j-j/e) : ℕ) ≤ (a j).order := by
  apply CubicDescentBounds.leading_order_from_affine_initial a j (m+1) e he top
  intro h _ below
  have H := DFunLike.congr_fun (twisted_rotation m w B) (clear a j m)
  have fixed := H.symm.trans invariant
  have eqn := lowest_slice_affine a j m h hm w v hw (rescale w B-C (w^m)*B) below fixed
  have rotConst : constantCoeff (rescale w B) = constantCoeff B := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff_apply]
  have shift : constantCoeff (rescale w B - C (w^m)*B) = (1-w^m)*constantCoeff B := by
    rw [map_sub,rotConst,map_mul,constantCoeff_C]; ring
  rw [shift] at eqn
  refine ⟨w^m, constantCoeff B, (w^h)⁻¹*v, pole, mul_ne_zero (inv_ne_zero (pow_ne_zero _ hw)) hv,
    period, ?_⟩
  have h' := congrArg (fun p : Polynomial K => Polynomial.C ((w^h)⁻¹)*p) eqn
  simpa only [← mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ hw),map_one,one_mul] using h'

end
end CubicScaledOre
