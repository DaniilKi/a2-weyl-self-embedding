import NamedSymbols
import ImageSymbol
import FractionFieldSymbol

/-! The concrete polynomial and fraction image-symbol tests of WeylSymbolData. -/
namespace RankTwoAudit.PhysicalImage
open RankTwo RankTwo.Fractions
noncomputable section
local instance : Field CoefficientField := RatFunc.instField ℂ
local instance : Field ParameterField := RatFunc.instField CoefficientField
local instance : Field SymbolField := RatFunc.instField ParameterField

theorem polynomial_image (w : W) : PhysicalFieldSymbol.lead (phi w) ∈ BaseSymbolField :=
  ImageSymbol.image_symbol_of_components NamedSymbols.T_at NamedSymbols.D_at w

theorem exists_symbol : ∃ s : PowerBasisTransfer.Symbol F SymbolField,
    (∀ w, s.lead (ofWeyl w) = PhysicalFieldSymbol.lead w) ∧ s.lead fibreZ = RatFunc.X ∧
    ∀ j, s.lead (phiFraction j) ∈ BaseSymbolField := by
  obtain ⟨s,ext,z⟩ := FractionFieldSymbol.exists_symbol
  exact ⟨s,ext,z,image_symbol_of_polynomials BaseSymbolField s (fun w => by rw [ext]; exact polynomial_image w)⟩

#print axioms polynomial_image
#print axioms exists_symbol
end
end RankTwoAudit.PhysicalImage
