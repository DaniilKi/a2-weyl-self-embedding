import CubicGermFaithfulness
import CubicOperatorCoordinate
import CubicRotationInvariance

namespace CubicRamification
open AlgebraicAnalysis OreDivision OreAssociativity CubicScaledOre CubicOreDescent PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private instance (m : ℕ) : CharZero (LocalDivision K m) :=
  charZero_of_injective_ringHom (f := (seriesEmbedding m).comp (C (R := K)))
    ((seriesEmbedding_injective m).comp C_injective)

theorem regularRealization_injective (m : ℕ) :
    Function.Injective (regularRealization (K := K) m) := by
  unfold regularRealization
  apply oreLift_injective _ _ (localCoordinate K m) (seriesEmbedding_injective m)
  · change CubicPrincipalCoefficient.bracket (seriesEmbedding m (X : PowerSeries K)) (localDerivative K m) = 1
    simpa only [derivative_X,map_one] using localDerivative_on_series (K := K) m X
  · intro a
    exact (Commute.all a X).map (seriesEmbedding m)

private def multiplication : PowerSeries K →+* Module.End K (PowerSeries K) where
  toFun := LinearMap.mulLeft K
  map_one' := by ext f : 1; exact one_mul _
  map_zero' := by ext f : 1; exact zero_mul _
  map_mul' a b := by ext f : 1; exact mul_assoc _ _ _
  map_add' a b := by ext f : 1; exact add_mul _ _ _

def functionalTarget : OreAmbient (PowerSeries K) (Module.End K (PowerSeries K)) (regularDerivative K) where
  embed := multiplication
  x := derivative.toLinearMap
  relation a := by
    ext f : 1
    change derivative (a*f) = a*derivative f + derivative a*f
    rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring

def functionalAction : NormalOre (regularDerivative K) →+* Module.End K (PowerSeries K) :=
  oreLift _ functionalTarget

theorem regular_gauge_member (m : ℕ) (g : PowerSeries K) (unit : constantCoeff g=1)
    (L : LocalDivision K m) (reg : L ∈ (regularRealization (K := K) m).range) :
    seriesEmbedding m g*L*(seriesEmbedding m g)⁻¹ ∈ (regularRealization (K := K) m).range := by
  let S := (regularRealization (K := K) m).range
  have cf (f : PowerSeries K) : seriesEmbedding m f ∈ S :=
    ⟨normalCoefficient _ f,regularRealization_coeff m f⟩
  have id : seriesEmbedding m g * seriesEmbedding m g⁻¹ = 1 := by
    rw [← map_mul,PowerSeries.mul_inv_cancel _ (unit ▸ one_ne_zero),map_one]
  have inv : (seriesEmbedding m g)⁻¹ = seriesEmbedding m g⁻¹ := by
    rw [← inv_mul_cancel_left₀ (left_ne_zero_of_mul (id ▸ one_ne_zero)) (seriesEmbedding m g⁻¹),id,mul_one]
  rw [inv]
  exact S.mul_mem (S.mul_mem (cf _) reg) (cf _)

end
end CubicRamification
