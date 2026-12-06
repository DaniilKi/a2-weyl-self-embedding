import CubicOreProduct
import CubicOreFractions
import Mathlib.Algebra.Polynomial.EraseLead

namespace CubicOreDescent
open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreDivision Polynomial
noncomputable section

variable {F L : Type*} [DivisionRing F] [DivisionRing L] (dF : OreDivisionDerivation F) (dL : OreDivisionDerivation L)
    (f : F →+* L) (compat : ∀ a, f (dF a) = dL (f a))

private def extensionTarget : OreAmbient F (NormalOre dL) dF where
  embed := (normalCoefficient dL).comp f
  x := normalVariable dL
  relation a := by
    change normalVariable dL * normalCoefficient dL (f a) =
      normalCoefficient dL (f a)*normalVariable dL + normalCoefficient dL (f (dF a))
    rw [normalVariable_mul_coefficient,compat]

def extend : NormalOre dF →+* NormalOre dL := oreLift _ (extensionTarget dF dL f compat)

theorem extend_normal (p : Polynomial F) :
    extend dF dL f compat (normalForm dF p) = normalForm dL (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [normalForm_add,map_add,Polynomial.map_add,normalForm_add,ha,hb]
  | monomial n a =>
    rw [Polynomial.map_monomial,normalForm_monomial,normalForm_monomial,map_mul,map_pow]
    change oreLift _ _ (normalCoefficient dF a) * (oreLift _ _ (normalVariable dF))^n = _
    rw [oreLift_coefficient,oreLift_variable]; rfl

include dF compat in
/-- Division-ring fractions introduce no extra finite normal polynomials on
extending a differential coefficient field. Right multiplication by d recovers
the leading coefficient, and removing that term preserves the same denominator. -/
theorem finite_quotient_descends (z : Polynomial L) (p d : Polynomial F) (hd : d ≠ 0)
    (eqn : normalForm dL z * normalForm dL (d.map f) = normalForm dL (p.map f)) :
    ∃ q : Polynomial F, q.map f = z := by
  classical
  by_cases hz : z = 0
  · exact ⟨0,by simp [hz]⟩
  have den : d.map f ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr hd
  have product := normalForm_injective dL ((normalForm_mul dL z (d.map f)).trans eqn)
  have top := CubicOreProduct.coefficient_top dL z (d.map f) hz den
  rw [product,coeff_map,natDegree_map_eq_of_injective f.injective,
      leadingCoeff_map_of_injective f.injective] at top
  let c := p.coeff (z.natDegree + d.natDegree) / d.leadingCoeff
  have hc : f c = z.leadingCoeff := by
    dsimp [c]; rw [map_div₀,div_eq_iff,top]
    exact (map_ne_zero_iff f f.injective).mpr (leadingCoeff_ne_zero.mpr hd)
  let M := monomial z.natDegree c
  have hm : M.map f = monomial z.natDegree z.leadingCoeff := by rw [show M = monomial _ c from rfl,map_monomial,hc]
  have decomp : z.eraseLead + M.map f = z := hm ▸ z.eraseLead_add_monomial_natDegree_leadingCoeff
  let rem := p - rightMul dF M d
  have hr : normalForm dL z.eraseLead * normalForm dL (d.map f) = normalForm dL (rem.map f) := by
    have image := congrArg (extend dF dL f compat) (normalForm_mul dF M d)
    simp only [map_mul,extend_normal] at image
    have H := eqn
    rw [← decomp,normalForm_add,add_mul] at H
    change _ = normalFormAddHom dL (Polynomial.mapRingHom f (p-rightMul dF M d))
    rw [map_sub,map_sub]
    change _ = normalForm dL (p.map f) - normalForm dL ((rightMul dF M d).map f)
    rw [image,← H,add_sub_cancel_right]
  obtain ⟨q,hq⟩ := finite_quotient_descends z.eraseLead rem d hd hr
  exact ⟨q+M,by rw [Polynomial.map_add,hq,decomp]⟩
termination_by z.support.card
decreasing_by exact eraseLead_support_card_lt hz

/-- The intersection of the larger differential polynomial ring and the
smaller differential division ring is the smaller differential polynomial ring. -/
theorem division_intersection {D : Type*} [DivisionRing D] (ι : NormalOre dL →+* D)
    (faithful : Function.Injective ι) (z : Polynomial L) :
    ι (normalForm dL z) ∈ Subfield.closure (Set.range (ι.comp (extend dF dL f compat))) ↔
      ∃ q : Polynomial F, q.map f = z := by
  constructor
  · intro mem
    let : IsNoetherianRing Fᵐᵒᵖ := inferInstance
    let := OreDerivationRightHilbertBasis.normalOre_op_isNoetherian_of_nontrivial dF
    obtain ⟨P,B,nz,eqn⟩ := CubicComponentBalance.clear_noetherian_image _ mem
    obtain ⟨p,rfl⟩ := normalForm_surjective dF P
    obtain ⟨d,rfl⟩ := normalForm_surjective dF B
    have hd : d ≠ 0 := fun h => nz (by simp [h])
    simp only [RingHom.comp_apply,extend_normal,← ι.map_mul] at eqn
    exact finite_quotient_descends dF dL f compat z p d hd (faithful eqn)
  · rintro ⟨q,rfl⟩
    exact Subfield.subset_closure ⟨normalForm dF q,congrArg ι (extend_normal dF dL f compat q)⟩

end
end CubicOreDescent
