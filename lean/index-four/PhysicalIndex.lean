import PhysicalImage
import UpperBounds

/-! Assembly against the existing owning WeylSymbolData record. Verification
status for the complete dependency chain is recorded in CURRENT.md. -/
namespace RankTwoAudit.PhysicalIndex
open RankTwo RankTwo.Fractions MulOpposite GeneratorRecovery
noncomputable section
local instance : Field CoefficientField := RatFunc.instField ℂ
local instance : Field ParameterField := RatFunc.instField CoefficientField
local instance : Field SymbolField := RatFunc.instField ParameterField

theorem data_exists : Nonempty WeylSymbolData := by
  let := Module.compHom F phiFraction
  let := Module.compHom F phiFraction.op
  obtain ⟨s,_,z,scalar⟩ := PhysicalImage.exists_symbol
  refine ⟨weylSymbolDataOfTables s scalar z (fun i => ofWeyl (rightFamily i))
    (fun i => ofWeyl (leftFamily i)) ?_ ?_ ?_ ?_⟩
  · rw [UpperBounds.right_upper]; exact Submodule.mem_top
  · rw [UpperBounds.left_upper]; exact Submodule.mem_top
  · intro i j; rw [UpperBounds.right_upper]; exact Submodule.mem_top
  · intro i j; rw [UpperBounds.left_upper]; exact Submodule.mem_top

theorem indices :
    @Module.finrank Fᵐᵒᵖ F _ _ (Module.compHom F phiFraction.op) = 4 ∧ imageLeftDimension = 4 := by
  obtain ⟨d⟩ := data_exists
  let := Module.compHom F phiFraction.op
  exact ⟨by simpa using Module.finrank_eq_card_basis d.rightBasis,d.leftDimension⟩

theorem no_intermediate (U : Subring F) (inc : phiFraction.range ≤ U) :
    U = phiFraction.range ∨ U = ⊤ := by
  obtain ⟨d⟩ := data_exists
  exact no_intermediate_subring_of_symbol_data d U inc

#print axioms data_exists
#print axioms indices
#print axioms no_intermediate
end
end RankTwoAudit.PhysicalIndex
