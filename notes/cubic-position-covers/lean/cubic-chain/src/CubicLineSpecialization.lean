import CubicPositionLine
import CubicNormalizedGerm
import CubicMeromorphicGerm

namespace CubicComponentBalance.Chart.SourceGerm
open PowerSeries CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Evaluate base rational functions at the transcendental value of r. -/
def baseValue (r : K) (hr : Transcendental ℚ r) : BaseLine →+* K :=
  IsFractionRing.lift (g := (Polynomial.aeval r : Polynomial ℚ →ₐ[ℚ] K).toRingHom) (transcendental_iff_injective.mp hr)

theorem baseValue_X (r : K) (hr : Transcendental ℚ r) : baseValue r hr RatFunc.X = r := by
  rw [← RatFunc.algebraMap_X,baseValue,IsFractionRing.lift_algebraMap]
  exact Polynomial.aeval_X _

def lineGerm (c : SourceGerm K) : SourceLine →+* Meromorphic K :=
  (meromorphicGerm c.onRegular c.onRegular_injective).comp positionLineEquiv.symm.toRingHom

private theorem lineGerm_coordinate (c : SourceGerm K) (v : A) (m : ℕ) :
    meromorphicLocal m (c.lineGerm (linePolynomials v)) = c.onPositions m (positionInclusion (pencil v)) := by
  rw [← positionLine_coordinate]
  change meromorphicLocal m (meromorphicGerm c.onRegular c.onRegular_injective (positionLineEquiv.symm (positionLineEquiv _))) = _
  rw [positionLineEquiv.symm_apply_apply,meromorphicGerm_at]; rfl

theorem lineGerm_X (c : SourceGerm K) : c.lineGerm RatFunc.X = series K (PowerSeries.C c.a+c.T) := by
  apply (meromorphicLocal (K := K) 0).injective
  rw [← line_parameter,c.lineGerm_coordinate,pencil_x,c.onPositions_regular,regularGerm_parameter,meromorphic_series]
  rw [lineParameter,PowerSeries.subst_add c.ht,PowerSeries.subst_C,PowerSeries.subst_X c.ht]; rfl

theorem lineGerm_base_X (c : SourceGerm K) : c.lineGerm (RatFunc.C (RatFunc.X : BaseLine)) =
    series K (PowerSeries.C c.r) := by
  apply (meromorphicLocal (K := K) 0).injective
  rw [← line_base,c.lineGerm_coordinate,pencil_q,c.base_constant,meromorphic_series]

theorem lineGerm_base (c : SourceGerm K) (b : BaseLine) :
    c.lineGerm (RatFunc.C b) = series K (PowerSeries.C (baseValue c.r c.generic b)) := by
  let f := c.lineGerm.comp RatFunc.C
  let g := ((series K).comp PowerSeries.C).comp (baseValue c.r c.generic)
  have eqn : f = g := by
    apply IsFractionRing.ringHom_ext (A := Polynomial ℚ)
    suffices H : f.comp (algebraMap (Polynomial ℚ) BaseLine) = g.comp (algebraMap (Polynomial ℚ) BaseLine) by exact DFunLike.congr_fun H
    apply Polynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (Subsingleton.elim
        ((f.comp (algebraMap (Polynomial ℚ) BaseLine)).comp Polynomial.C)
        ((g.comp (algebraMap (Polynomial ℚ) BaseLine)).comp Polynomial.C)) a
    · change c.lineGerm (RatFunc.C (RatFunc.X : BaseLine)) = series K (PowerSeries.C (baseValue c.r c.generic RatFunc.X))
      rw [c.lineGerm_base_X,baseValue_X]
  exact DFunLike.congr_fun eqn b

/-- Specializing a polynomial on the generic source line is ordinary Taylor
substitution at t=a followed by the chosen inverse parameter change. -/
theorem lineGerm_polynomial (c : SourceGerm K) (p : Polynomial BaseLine) :
    c.lineGerm (algebraMap (Polynomial BaseLine) SourceLine p) =
      series K ((germ c.a (p.map (baseValue c.r c.generic))).subst c.T) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,Polynomial.map_add, germ,Polynomial.add_comp,Polynomial.coe_add,
      PowerSeries.subst_add c.ht] at hp hq ⊢
    rw [hp,hq]
  | monomial n a =>
    rw [RatFunc.algebraMap_monomial,map_mul,map_pow,c.lineGerm_base,c.lineGerm_X,← map_pow,← map_mul]
    congr 1
    simp [germ,← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.mul_comp,
      Polynomial.pow_comp,PowerSeries.subst_mul c.ht,PowerSeries.subst_pow c.ht,PowerSeries.subst_add c.ht,
      PowerSeries.subst_X c.ht,add_comm] <;> rfl

/-- Both reduced polynomials in an arbitrary rational position specialize
in the same source germ, including when the specialized denominator vanishes
at the centre of that germ. -/
theorem rational_position_germ (c : SourceGerm K) (u : positionField) :
    let v := positionLineEquiv u
    meromorphicGerm c.onRegular c.onRegular_injective u =
      series K ((germ c.a (v.num.map (baseValue c.r c.generic))).subst c.T) /
      series K ((germ c.a (v.denom.map (baseValue c.r c.generic))).subst c.T) := by
  intro v
  have E : c.lineGerm v = meromorphicGerm c.onRegular c.onRegular_injective u :=
    congrArg (meromorphicGerm c.onRegular c.onRegular_injective) (positionLineEquiv.symm_apply_apply u)
  rw [← E]
  calc c.lineGerm v = c.lineGerm (algebraMap _ SourceLine v.num / algebraMap _ SourceLine v.denom) :=
         congrArg c.lineGerm (RatFunc.num_div_denom v).symm
       _ = _ := by rw [map_div₀,c.lineGerm_polynomial,c.lineGerm_polynomial]

end
end CubicComponentBalance.Chart.SourceGerm
