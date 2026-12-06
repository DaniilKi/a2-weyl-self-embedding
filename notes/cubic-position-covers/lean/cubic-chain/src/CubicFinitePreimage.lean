import CubicPointRegularity
import CubicTargetFunction

namespace CubicComponentBalance.Chart.SourceGerm
open PowerSeries CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem reduced_denominator (p q : Polynomial K) (cop : IsCoprime p q)
    (U v : PowerSeries K) (nz : v ≠ 0)
    (eqn : series K v = (series K (p.eval₂ C U)) / (series K (q.eval₂ C U))) :
    q.eval (constantCoeff U) ≠ 0 := by
  let inj := IsFractionRing.injective (PowerSeries K) (Meromorphic K)
  have dn : series K (q.eval₂ C U) ≠ 0 := by
    intro z; rw [z,div_zero] at eqn; exact nz ((map_eq_zero_iff _ inj).mp eqn)
  have prod := inj (((series K).map_mul v (q.eval₂ C U)).trans ((eq_div_iff dn).mp eqn))
  have H := congrArg (constantCoeff (R := K)) prod
  have ev (P : Polynomial K) : constantCoeff (P.eval₂ C U) = P.eval (constantCoeff U) := by
    rw [Polynomial.hom_eval₂]
    congr 1
  rw [map_mul,ev,ev] at H
  intro root
  rw [root,mul_zero] at H
  obtain ⟨A,B,eq⟩ := cop
  have bad := congrArg (Polynomial.eval (constantCoeff U)) eq
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,H.symm,root,mul_zero,mul_zero,zero_add,Polynomial.eval_one] at bad
  exact zero_ne_one bad

theorem finite_denominator_at_chart (c : SourceGerm K) (u h : positionField) (hn : positionDerivative u ≠ 0)
    (U : PowerSeries K) (ev : meromorphicGerm c.onRegular c.onRegular_injective u = series K U)
    (L : longitudinal) (nz : L ≠ 0) (p : Polynomial (targetPositions u))
    (row : embedChart L = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i)
    (tr : Transcendental BaseLine (positionLineEquiv u)) (F : RatFunc BaseLine) (fn : F ≠ 0)
    (rep : placeTarget u tr F = positionLineEquiv (Subfield.inclusion (targetPositions_le u.property) p.leadingCoeff)) :
    (F.denom.map (baseValue c.r c.generic)).eval (constantCoeff U) ≠ 0 := by
  obtain ⟨v,H⟩ := c.regular_leading_at_finite_position u h hn U ev L nz p row
  let ι := baseValue c.r c.generic
  have val := c.target_function_germ u tr p.leadingCoeff F rep
  dsimp only at val
  rw [ev,H] at val
  have calcEval (P : Polynomial BaseLine) : series K ((P.map ι).eval₂ C U) =
      P.eval₂ (((series K).comp C).comp ι) (series K U) := by
    rw [Polynomial.hom_eval₂,Polynomial.eval₂_map]
  have vn : v ≠ 0 := by
    intro z; rw [z,map_zero] at H
    have bz := (map_eq_zero_iff _ (meromorphicGerm c.onRegular c.onRegular_injective).injective).mp H
    rw [bz,map_zero] at rep
    exact fn ((map_eq_zero_iff _ (placeTarget u tr).injective).mp rep)
  apply reduced_denominator _ _ (F.isCoprime_num_denom.map (Polynomial.mapRingHom ι)) U v vn
  exact val.trans (congrArg₂ (· / ·) (calcEval F.num).symm (calcEval F.denom).symm)

/-- An interior finite preimage rules out a target pole for the principal
coefficient, for any rational twist, including at unramified points. -/
theorem denominator_at_finite_preimage {r a : K} (hr : Transcendental ℚ r) (ha : a ≠ 0)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (L : longitudinal) (nz : L ≠ 0) (p : Polynomial (targetPositions u))
    (row : embedChart L = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i)
    (tr : Transcendental BaseLine (positionLineEquiv u)) (F : RatFunc BaseLine) (fn : F ≠ 0)
    (rep : placeTarget u tr F = positionLineEquiv (Subfield.inclusion (targetPositions_le u.property) p.leadingCoeff)) :
    let ι := baseValue r hr
    let N := (positionLineEquiv u).num.map ι
    let D := (positionLineEquiv u).denom.map ι
    D.eval a ≠ 0 → (F.denom.map ι).eval (N.eval a / D.eval a) ≠ 0 := by
  intro ι N D dn
  let c : SourceGerm K := ⟨r,hr,a,ha,X,X,HasSubst.X',HasSubst.X',X_subst _,X_subst _⟩
  let U := germ a N * (germ a D)⁻¹
  have unit : constantCoeff (germ a D) ≠ 0 := by rw [germ_residue]; exact dn
  have id := congrArg (series K) (PowerSeries.mul_inv_cancel (germ a D) unit)
  rw [map_mul,map_one] at id
  have nd : series K (germ a D) ≠ 0 := left_ne_zero_of_mul (id ▸ one_ne_zero)
  have inv : (series K (germ a D))⁻¹ = series K (germ a D)⁻¹ := by
    apply mul_left_cancel₀ nd
    rw [mul_inv_cancel₀ nd,id]
  have eval := c.rational_position_germ u
  change meromorphicGerm _ _ u = series K ((germ a N).subst X) / series K ((germ a D).subst X) at eval
  rw [X_subst,X_subst,div_eq_mul_inv,inv,← map_mul] at eval
  have regular := c.finite_denominator_at_chart u h hn U eval L nz p row tr F fn rep
  have residue : constantCoeff U = N.eval a / D.eval a := by
    rw [show U = _ from rfl,map_mul,constantCoeff_inv,germ_residue,germ_residue,div_eq_mul_inv]
  rw [residue] at regular
  exact regular

end
end CubicComponentBalance.Chart.SourceGerm
