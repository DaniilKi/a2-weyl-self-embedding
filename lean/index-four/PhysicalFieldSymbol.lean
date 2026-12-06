import FieldEvaluation
import StencilProduct
import PhysicalSymbol
import FibrePolynomial

/-! Concrete polynomial leading coefficient in the exact field of
WeylPowerBasis.lean. -/
namespace RankTwoAudit.PhysicalFieldSymbol
open RankTwo RankTwo.Fractions ChartStencil StencilProduct GradedLeading FieldEvaluation
noncomputable section
local instance : Field CoefficientField := RatFunc.instField ℂ
local instance : Field ParameterField := RatFunc.instField CoefficientField
local instance : Field SymbolField := RatFunc.instField ParameterField

def lead : W →*₀ SymbolField := evaluate.toMonoidWithZeroHom.comp polynomialLead
def coeffEval : Coeff →+ SymbolField :=
  evaluate.toAddMonoidHom.comp (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap.toAddMonoidHom
def fieldLayers : W →+ (Degree →₀ SymbolField) :=
  (Finsupp.mapRange.addMonoidHom coeffEval).comp expansion

theorem layer_value (x : W) (g : Degree) :
    fieldLayers x g = evaluate (component g (normal x)) := rfl

theorem layer_zero (x : W) (g : Degree) :
    fieldLayers x g = 0 ↔ component g (normal x) = 0 := by
  rw [layer_value]
  constructor
  · intro h
    by_contra ne
    exact evaluate_homogeneous_ne_zero _ ne (ofLex g).2 (homogeneous _ _ ) h
  · intro h
    rw [h,map_zero]

theorem fieldLayers_injective : Function.Injective fieldLayers := by
  intro x y eq
  have sub : fieldLayers (x-y) = 0 := by simp [eq]
  have raw : expansion (x-y) = 0 := by
    ext g a
    have z := (layer_zero (x-y) g).mp (congrArg (fun w : Degree →₀ SymbolField => w g) sub)
    exact congrArg (fun c : Laurent => c.coeff a) z
  exact sub_eq_zero.mp (expansion_injective (raw.trans expansion.map_zero.symm))

theorem lead_eq_highest (x : W) : lead x = highest (fieldLayers x) := by
  by_cases hx : x=0
  · simp [hx,highest]
  have nn : normal x ≠ 0 := fun h => hx (normal_injective (h.trans normalAdd.map_zero.symm))
  obtain ⟨M,hm,hn,eq⟩ := peak (normal x) nn
  change evaluate (principal (normal x)) = _
  rw [eq,←layer_value]
  symm
  apply highest_at ((layer_zero x M).not.mpr hn)
  intro z nz
  by_contra! lt
  apply nz
  apply (layer_zero x z).mpr
  have expr := congrArg (component z) (reconstruct (normal x))
  rw [←expr,map_sum]
  apply Finset.sum_eq_zero
  intro u hu
  rw [component_term,if_neg (ne_of_lt (lt_of_le_of_lt (hm u hu) lt))]

theorem regular (x : W) (hx : x ≠ 0) : lead x ≠ 0 := by
  rw [lead_eq_highest]
  apply highest_ne_zero
  exact fun h => hx (fieldLayers_injective (h.trans fieldLayers.map_zero.symm))

theorem four_term_rule (x : Fin 4 → W) (hx : ∃ i, x i ≠ 0) :
    ∃ I : Finset (Fin 4), I.Nonempty ∧ (∀ i ∈ I, x i ≠ 0) ∧
      ((∑ i ∈ I, lead (x i)) ≠ 0 → lead (∑ i, x i) = ∑ i ∈ I, lead (x i)) := by
  simpa only [lead_eq_highest] using topSum fieldLayers fieldLayers_injective x hx

theorem lead_z : lead LaurentChart.Zw = RatFunc.X := by
  change evaluate (AddMonoidAlgebra.ofCoeff (PhysicalSymbol.lead LaurentChart.Zw)) = _
  rw [PhysicalSymbol.z_leading]
  exact evaluate_z

#print axioms lead
#print axioms regular
#print axioms four_term_rule
#print axioms lead_z
end
end RankTwoAudit.PhysicalFieldSymbol
