import CubicLocalOperator
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Algebra.Field.Subfield.Basic

namespace CubicScaledOre
open AlgebraicAnalysis.OreAssociativity PowerSeries
noncomputable section
variable {K : Type*} [Field K]

private theorem affine_identity (m : ℕ) : affineMap (K := K) m 1 0 = RingHom.id _ := by
  symm
  apply oreLift_unique
  · intro f; change cf m f = cf m (rescale 1 f); simp [rescale_one]
  · change Z K m = cf m (C ((1 : K)^m))*Z K m + cf m 0
    simp

private theorem affine_injective (m : ℕ) (w : K) (hw : w ≠ 0) (B : PowerSeries K) :
    Function.Injective (affineMap m w B) := by
  let A := -(C ((w^m)⁻¹)*rescale w⁻¹ B)
  have shift : C (w^m)*A + rescale w⁻¹ B = 0 := by
    rw [show C (w^m)*A = -(C (w^m) * C ((w^m)⁻¹) * rescale w⁻¹ B) by simp only [A,mul_neg,mul_assoc],← map_mul,mul_inv_cancel₀ (pow_ne_zero _ hw),map_one,one_mul,neg_add_cancel]
  have eqn := affine_comp m w⁻¹ w A B
  rw [mul_inv_cancel₀ hw,shift,affine_identity] at eqn
  intro u v h
  have inv (t : Operators K m) := DFunLike.congr_fun eqn t
  exact (inv u).symm.trans ((congrArg (affineMap m w⁻¹ A) h).trans (inv v))

def rotationShift (m : ℕ) (w : K) (B : PowerSeries K) := rescale w B - C (w^m)*B

def localRotation (m : ℕ) (w : K) (hw : w ≠ 0) (B : PowerSeries K) :
    LocalDivision K m →+* LocalDivision K m :=
  extendLocal m (affineMap m w (rotationShift m w B)) (affine_injective m w hw _)

theorem rotation_regular (m : ℕ) (w : K) (hw : w ≠ 0) (B : PowerSeries K) (L : Operators K m) :
    localRotation m w hw B (includeRegular m L) =
      includeRegular m (affineMap m w (rotationShift m w B) L) := extendLocal_regular .. 

theorem rotation_series (m : ℕ) (w : K) (hw : w ≠ 0) (B f : PowerSeries K) :
    localRotation m w hw B (seriesEmbedding m f) = seriesEmbedding m (rescale w f) := by
  change localRotation m w hw B (includeRegular m (cf m f)) = _
  rw [rotation_regular,affine_cf]; rfl

theorem rotation_coordinate_power (m : ℕ) (w : K) (hw : w ≠ 0) (B : PowerSeries K) (k : ℕ) :
    localRotation m w hw B (localCoordinate K m ^ k) =
      seriesEmbedding m (C (w^k)) * localCoordinate K m ^ k := by
  change localRotation m w hw B ((seriesEmbedding m X)^k) = _
  rw [← map_pow,rotation_series,map_pow,rescale_X,mul_pow,← map_pow C,map_mul,map_pow]
  rw [(seriesEmbedding m).map_pow X]; rfl

/-- In the monomial chart u=z^e the translated target derivative is
(e z^(m+e))⁻¹ (Z−B). -/
def targetDerivative (m e : ℕ) (B : PowerSeries K) : LocalDivision K m :=
  (e : LocalDivision K m)⁻¹ * ((localCoordinate K m ^ (m+e))⁻¹ *
    (includeRegular m (Z K m) - seriesEmbedding m B))

theorem rotation_targetDerivative (m e : ℕ) (w : K) (hw : w ≠ 0) (root : w^e=1)
    (B : PowerSeries K) : localRotation m w hw B (targetDerivative m e B) = targetDerivative m e B := by
  let scaleFactor := seriesEmbedding m (C (w^m))
  have unit : scaleFactor ≠ 0 := fun h => (pow_ne_zero m hw) (C_injective
    (seriesEmbedding_injective m (h.trans ((seriesEmbedding m).map_zero.symm)) |>.trans C.map_zero.symm))
  have transformed : localRotation m w hw B (includeRegular m (Z K m) - seriesEmbedding m B) =
      scaleFactor*(includeRegular m (Z K m)-seriesEmbedding m B) := by
    rw [map_sub,rotation_regular,affine_Z,map_add,(includeRegular m).map_mul,rotation_series]
    change scaleFactor*includeRegular m (Z K m)+seriesEmbedding m (rotationShift m w B) -
      seriesEmbedding m (rescale w B) = _
    rw [rotationShift,map_sub,map_mul,mul_sub]
    change scaleFactor*_ + (_-scaleFactor*_) - _ = scaleFactor*_ - scaleFactor*_
    abel
  simp only [targetDerivative,map_mul,map_inv₀,map_natCast,transformed,rotation_coordinate_power,pow_add w,root,mul_one,
    mul_inv_rev]
  change _ * ((_ * scaleFactor⁻¹)*(scaleFactor*_)) = _
  rw [mul_assoc _ scaleFactor⁻¹,← mul_assoc scaleFactor⁻¹,inv_mul_cancel₀ unit,one_mul]

/-- All invariant coefficient series, together with the twisted derivative,
generate a division subring fixed pointwise by the conjugated rotation. -/
def targetField (m e : ℕ) (w : K) (B : PowerSeries K) : Subfield (LocalDivision K m) :=
  Subfield.closure (insert (targetDerivative m e B)
    (seriesEmbedding m '' {f : PowerSeries K | rescale w f = f}))

theorem target_series_mem (m e : ℕ) (he : e ≠ 0) (w : K) (root : w^e = 1)
    (B f : PowerSeries K) : seriesEmbedding m (expand e he f) ∈ targetField m e w B := by
  apply Subfield.subset_closure
  apply Set.mem_insert_of_mem
  refine ⟨expand e he f,?_,rfl⟩
  change rescale w (expand e he f) = expand e he f
  ext n
  rw [coeff_rescale]
  by_cases h : e ∣ n
  · obtain ⟨i,rfl⟩ := h
    simp [pow_mul,root]
  · rw [coeff_expand_of_not_dvd e he f h,mul_zero]

theorem target_coordinate_mem (m e : ℕ) (he : e ≠ 0) (w : K) (root : w^e = 1)
    (B : PowerSeries K) : localCoordinate K m ^ e ∈ targetField m e w B := by
  simpa only [expand_X,map_pow,localCoordinate] using target_series_mem m e he w root B X

theorem targetField_fixed (m e : ℕ) (w : K) (hw : w ≠ 0) (root : w^e=1) (B : PowerSeries K) :
    targetField m e w B ≤ RingHom.eqLocusField (localRotation m w hw B) (RingHom.id _) := by
  apply Subfield.closure_le.mpr
  rintro t (rfl | ⟨f,hf,rfl⟩)
  · exact rotation_targetDerivative m e w hw root B
  · change localRotation m w hw B (seriesEmbedding m f) = seriesEmbedding m f
    rw [rotation_series,hf]

/-- Local pullback inequality for a regular target-field operator in the
monomial ramification chart; invariance follows from field membership. -/
theorem target_field_leading_order (a : ℕ → PowerSeries K) (j m e : ℕ) (hm : m ≠ 0) (he : e ≠ 0)
    (top : a j ≠ 0) (w : K) (hw : w ≠ 0) (root : w^e = 1) (period : IsPrimitiveRoot (w^m) e)
    (B : PowerSeries K) (pole : constantCoeff B ≠ 0) (mem : localOperator m a j ∈ targetField m e w B) :
    ((m+1)*(j-j/e) : ℕ) ≤ (a j).order := by
  let k := (m+1)*j
  have fixed : localRotation m w hw B (localOperator m a j) = localOperator m a j :=
    targetField_fixed m e w hw root B mem
  apply leading_order_of_twisted_rotation a j m e hm he top w (w^k) hw (pow_ne_zero _ hw) period B pole
  have twist := DFunLike.congr_fun (twisted_rotation m w B) (clear a j m)
  apply twist.trans
  apply includeRegular_injective m
  change includeRegular m (affineMap m w (rotationShift m w B) (clear a j m)) = _
  rw [← rotation_regular m w hw B,clear_realized,map_mul,rotation_coordinate_power,fixed,
    (includeRegular m).map_mul,clear_realized,mul_assoc]
  rfl

end
end CubicScaledOre
