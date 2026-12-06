import CubicInfinityMultiplicity
import CubicTargetFunction

namespace CubicComponentBalance.Chart.SourceGerm
open PowerSeries CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The pole calculation bounds the degrees of the original global rational
coefficient, after the reciprocal Jacobian of its tensor power is included. -/
theorem target_infinity_order (c : SourceGerm K) (u : positionField)
    (tr : Transcendental BaseLine (positionLineEquiv u)) (v : targetPositions u) (F : RatFunc BaseLine) (nz : F ≠ 0)
    (rep : placeTarget u tr F = positionLineEquiv (Subfield.inclusion (targetPositions_le u.property) v))
    (e : ℕ) (he : e ≠ 0) (j : ℕ) (f : PowerSeries K)
    (mon : (meromorphicGerm c.onRegular c.onRegular_injective u)⁻¹=uniformizer K^e)
    (top : meromorphicGerm c.onRegular c.onRegular_injective
      (Subfield.inclusion (targetPositions_le u.property) v * (-(u⁻¹^2))^j) = series K (expand e he f)) :
    f.order.toNat + F.num.natDegree = F.denom.natDegree+2*j := by
  let ι := baseValue c.r c.generic
  let N := F.num.map ι
  let D := F.denom.map ι
  let t := expandedGerm (K := K) e he X
  let M := meromorphicGerm c.onRegular c.onRegular_injective
  have param : t = uniformizer K^e := by
    change series K (expand e he X) = _
    rw [expand_X,map_pow]
  have recip : (M u)⁻¹=t := mon.trans param.symm
  have pos : M u=t⁻¹ := by rw [← recip,inv_inv]
  have H := c.target_function_germ u tr v F rep
  change M _ = _ at H
  have ev (p : Polynomial BaseLine) : (p.map ι).eval₂ ((series K).comp C) t⁻¹ =
      p.eval₂ (((series K).comp C).comp ι) (M u) := by rw [Polynomial.eval₂_map,pos]
  have val : N.eval₂ ((series K).comp C) t⁻¹ / D.eval₂ ((series K).comp C) t⁻¹ = M (Subfield.inclusion (targetPositions_le u.property) v) := by
    rw [show N = F.num.map ι from rfl,show D=F.denom.map ι from rfl,ev,ev]; exact H.symm
  have index := infinity_principal_degree e he N D
    ((Polynomial.map_ne_zero_iff ι.injective).mpr (RatFunc.num_ne_zero nz))
    ((Polynomial.map_ne_zero_iff ι.injective).mpr F.denom_ne_zero) j f
  have eqn : f.order.toNat + N.natDegree = D.natDegree+2*j := by
    apply index
    rw [val]
    change M _ * (-(t^2))^j = _
    rw [← recip,← map_inv₀,← M.map_pow,← M.map_neg,← M.map_pow,← M.map_mul]
    exact top
  simpa only [N,D,Polynomial.natDegree_map_eq_of_injective ι.injective] using eqn

end
end CubicComponentBalance.Chart.SourceGerm
