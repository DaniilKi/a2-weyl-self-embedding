import CubicTargetFunction
import CubicFiniteMultiplicity

namespace CubicComponentBalance.Chart.SourceGerm
open PowerSeries CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A local bound on a regular target series is a root-multiplicity bound
for the numerator of the single globally prescribed target rational function. -/
theorem target_numerator_order (c : SourceGerm K) (u : positionField)
    (tr : Transcendental BaseLine (positionLineEquiv u)) (v : targetPositions u) (F : RatFunc BaseLine) (nz : F ≠ 0)
    (rep : placeTarget u tr F = positionLineEquiv (Subfield.inclusion (targetPositions_le u.property) v))
    (e : ℕ) (he : e ≠ 0) (b : K) (f : PowerSeries K)
    (mon : meromorphicGerm c.onRegular c.onRegular_injective u = series K (C b+X^e))
    (top : meromorphicGerm c.onRegular c.onRegular_injective (Subfield.inclusion (targetPositions_le u.property) v) =
      series K (expand e he f)) :
    (F.denom.map (baseValue c.r c.generic)).eval b ≠ 0 ∧
      f.order.toNat=(F.num.map (baseValue c.r c.generic)).rootMultiplicity b := by
  let ι := baseValue c.r c.generic
  have H := c.target_function_germ u tr v F rep
  dsimp only at H
  rw [mon,top,finite_target_polynomial ι e he b F.num,finite_target_polynomial ι e he b F.denom] at H
  exact finite_principal_multiplicity e he b _ _ (F.isCoprime_num_denom.map (Polynomial.mapRingHom ι))
    ((Polynomial.map_ne_zero_iff ι.injective).mpr (RatFunc.num_ne_zero nz))
    ((Polynomial.map_ne_zero_iff ι.injective).mpr F.denom_ne_zero) f H.symm

end
end CubicComponentBalance.Chart.SourceGerm

