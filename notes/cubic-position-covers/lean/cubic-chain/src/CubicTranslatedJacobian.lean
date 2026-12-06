import CubicNormalizedGerm
import CubicMeromorphicGerm

namespace CubicComponentBalance.Chart.SourceGerm
open CubicScaledOre PowerSeries CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Translation of the target value by a geometric constant has zero derivative,
even when that constant does not belong to the original rational base field. -/
theorem translated_jacobian (c : SourceGerm K) (m e : ℕ) (u : positionField) (b : K)
    (eqn : meromorphicGerm c.onRegular c.onRegular_injective u = series K (C b+X^e)) :
    c.onPositions m (sourceDerivation u) = c.jacobian m*((e : LocalDivision K m)*localCoordinate K m^(e-1)) := by
  let f : PowerSeries K := C b+X^e
  have ev : c.onPositions m u = seriesEmbedding m f :=
    (meromorphicGerm_at c.onRegular c.onRegular_injective m u).symm.trans
      ((congrArg (meromorphicLocal m) eqn).trans (meromorphic_series m f))
  rw [← c.onPositions_derivative m u,ev]
  let J := (derivative c.S).subst c.T
  have comm := ((Commute.all f J).map (seriesEmbedding m)).eq
  have deriv := localDerivative_on_series m f
  change localDerivative K m*seriesEmbedding m f-seriesEmbedding m f*localDerivative K m = _ at deriv
  change seriesEmbedding m J*localDerivative K m*seriesEmbedding m f -
    seriesEmbedding m f*(seriesEmbedding m J*localDerivative K m) = _
  rw [← mul_assoc (seriesEmbedding m f),comm,mul_assoc,mul_assoc,← mul_sub,deriv]
  have formula : derivative f = C (e : K)*X^(e-1) := by
    simp only [f,map_add,derivative_C,zero_add,derivative_pow,derivative_X,mul_one,map_natCast]
  rw [formula,map_mul,map_natCast,map_natCast,map_pow]; rfl

theorem translated_scalar (c : SourceGerm K) (m e : ℕ) (he : e ≠ 0) (u : positionField) (b : K)
    (eqn : meromorphicGerm c.onRegular c.onRegular_injective u = series K (C b+X^e)) :
    c.onPositions m u ∈ targetScalars m e he := by
  have ev := congrArg (meromorphicLocal m) eqn
  rw [meromorphicGerm_at,meromorphic_series] at ev
  change c.onPositions m u = _ at ev
  rw [ev]
  apply Subfield.subset_closure
  refine ⟨C b+X,?_⟩
  change seriesEmbedding m (expand e he (C b+X : PowerSeries K)) = _
  rw [map_add,expand_C,expand_X]

end
end CubicComponentBalance.Chart.SourceGerm
