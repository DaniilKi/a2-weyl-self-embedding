import CubicRegularLeading
import CubicTranslatedJacobian

namespace CubicComponentBalance.Chart.SourceGerm
open CubicScaledOre CubicRamification PowerSeries CubicPrincipalCoefficient
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

private theorem commute_position (c : SourceGerm K) (m : ℕ) (u v : positionField) :
    Commute (c.onPositions m u) (c.onPositions m v) :=
  (show Commute u v from Subtype.ext (positions_commute u.property v.property).eq).map _

private theorem momentum_coordinate (c : SourceGerm K) (m : ℕ) (u h : positionField) (hn : positionDerivative u ≠ 0) :
    bracket (c.onPositions m u) (c.onOperators m (genericMomentum u h)) = 1 := by
  let x := c.onPositions m u
  let d := c.onPositions m (sourceDerivation u)
  have dn : d ≠ 0 := (map_ne_zero_iff _ (c.onPositions m).injective).mpr (fun z => hn (congrArg Subtype.val z))
  have hc := (c.commute_position m u (sourceDerivation u)).inv_right₀.eq
  have ht := (c.commute_position m h u).eq
  rw [c.local_momentum]
  change d⁻¹*(_+_)*x-x*(d⁻¹*(_+_))=1
  rw [mul_assoc,← mul_assoc x,hc,mul_assoc,← mul_sub,add_mul,mul_add,ht]
  have cancel (a b v : LocalDivision K m) : a+v-(b+v)=a-b := by abel
  rw [cancel,c.onPositions_derivative,inv_mul_cancel₀ dn]

private theorem source_jacobian_on (c : SourceGerm K) (m : ℕ) (u : positionField) (U : PowerSeries K)
    (ev : c.onPositions m u = seriesEmbedding m U) :
    c.onPositions m (sourceDerivation u) = c.jacobian m * seriesEmbedding m (derivative U) := by
  rw [← c.onPositions_derivative m u,ev]
  let J := (derivative c.S).subst c.T
  have comm := ((Commute.all U J).map (seriesEmbedding m)).eq
  have H := localDerivative_on_series m U
  change localDerivative K m*seriesEmbedding m U-seriesEmbedding m U*localDerivative K m = _ at H
  change seriesEmbedding m J*localDerivative K m*seriesEmbedding m U -
    seriesEmbedding m U*(seriesEmbedding m J*localDerivative K m) = _
  rw [← mul_assoc (seriesEmbedding m U),comm,mul_assoc,mul_assoc,← mul_sub,H]; rfl

theorem regular_leading_at_finite_position (c : SourceGerm K) (u h : positionField) (hn : positionDerivative u ≠ 0)
    (U : PowerSeries K) (ev : meromorphicGerm c.onRegular c.onRegular_injective u = series K U)
    (L : longitudinal) (nz : L ≠ 0) (p : Polynomial (targetPositions u))
    (row : embedChart L = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i) :
    ∃ v : PowerSeries K, meromorphicGerm c.onRegular c.onRegular_injective
      (Subfield.inclusion (targetPositions_le u.property) p.leadingCoeff) = series K v := by
  have loc := congrArg (meromorphicLocal 0) ev
  rw [meromorphicGerm_at,meromorphic_series] at loc
  change c.onPositions 0 u = seriesEmbedding 0 U at loc
  have d := c.source_jacobian_on 0 u U loc
  have dn : derivative U ≠ 0 := by
    intro z
    rw [z,map_zero,mul_zero] at d
    exact hn (congrArg Subtype.val ((map_eq_zero_iff _ (c.onPositions 0).injective).mp d))
  have unit := c.momentum_coordinate 0 u h hn
  rw [loc] at unit
  let F := (c.onPositions 0).comp (Subfield.inclusion (targetPositions_le u.property))
  have commute (b : targetPositions u) : Commute (F b) (seriesEmbedding 0 U) := by
    rw [← loc]; exact c.commute_position 0 _ u
  obtain ⟨v,H⟩ := regular_row_leading 0 U dn _ unit _ (c.transported_ne_zero 0 L nz) F commute
    (regular_at_ramification c.r c.a c.interior 0 c.S c.T c.ht c.st L) p (c.realize_prescribed_row 0 L u h p row)
  refine ⟨v,(meromorphicLocal (K := K) 0).injective ?_⟩
  rw [meromorphicGerm_at,meromorphic_series]
  exact H

end
end CubicComponentBalance.Chart.SourceGerm

