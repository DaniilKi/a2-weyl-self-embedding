import CubicOperatorCoordinate

namespace CubicRamification
open CubicScaledOre AlgebraicAnalysis.OreAssociativity PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem rotate_ordinary_derivative (w : K) (hw : w ≠ 0) :
    localRotation 0 w hw 0 (localDerivative K 0) = seriesEmbedding 0 (C w⁻¹)*localDerivative K 0 := by
  let ρ := localRotation 0 w hw (0 : PowerSeries K)
  let z := localCoordinate K 0
  let d := localDerivative K 0
  have zD : includeRegular 0 (Z K 0) = z*d := by simpa [z,d] using momentum_eq (K := K) 0
  have fix : ρ (includeRegular 0 (Z K 0)) = includeRegular 0 (Z K 0) := by
    dsimp only [ρ]
    rw [rotation_regular,affine_Z]
    simp [rotationShift]
  have rz : ρ z = seriesEmbedding 0 (C w)*z := by
    simpa only [pow_one] using rotation_coordinate_power 0 w hw (0 : PowerSeries K) 1
  have ez : seriesEmbedding 0 (C w : PowerSeries K) ≠ 0 :=
    (map_ne_zero_iff _ (seriesEmbedding_injective 0)).mpr ((map_ne_zero_iff _ C_injective).mpr hw)
  have comm : Commute z (seriesEmbedding 0 (C w⁻¹)) := (Commute.all X (C w⁻¹)).map (seriesEmbedding 0)
  have cancel : seriesEmbedding 0 (C w)*seriesEmbedding 0 (C w⁻¹)=1 := by
    rw [← map_mul,← map_mul,mul_inv_cancel₀ hw,map_one,map_one]
  change ρ d = _
  apply mul_left_cancel₀ (mul_ne_zero ez (localCoordinate_ne_zero 0))
  rw [zD,map_mul,rz] at fix
  rw [fix,mul_assoc,← mul_assoc z,comm.eq,mul_assoc,← mul_assoc,cancel,one_mul]

theorem derivative_commute_constant (m : ℕ) (s : K) :
    Commute (localDerivative K m) (seriesEmbedding m (C s)) := by
  apply sub_eq_zero.mp
  have eqn := localDerivative_on_series m (C s)
  rw [derivative_C,map_zero] at eqn
  exact eqn

end
end CubicRamification
