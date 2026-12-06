import PhysicalFieldSymbol
import DivisionSpan
import FibrePolynomial

/-! Unconditional extension of the explicit polynomial symbol to the
physical Weyl division ring, including the named rational element. -/
namespace RankTwoAudit.FractionFieldSymbol
open RankTwo RankTwo.Fractions
noncomputable section
local instance : Field CoefficientField := RatFunc.instField ℂ
local instance : Field ParameterField := RatFunc.instField CoefficientField
local instance : Field SymbolField := RatFunc.instField ParameterField

theorem exists_symbol : ∃ s : PowerBasisTransfer.Symbol F SymbolField,
    (∀ w, s.lead (ofWeyl w) = PhysicalFieldSymbol.lead w) ∧ s.lead fibreZ = RatFunc.X := by
  obtain ⟨s,ext⟩ := exists_fraction_symbol PhysicalFieldSymbol.lead PhysicalFieldSymbol.regular
    PhysicalFieldSymbol.four_term_rule
  exact ⟨s,ext,by rw [fibreZ_eq_polynomial,ext,PhysicalFieldSymbol.lead_z]⟩

theorem unique_lead {s t : PowerBasisTransfer.Symbol F SymbolField}
    (hs : ∀ w, s.lead (ofWeyl w) = PhysicalFieldSymbol.lead w)
    (ht : ∀ w, t.lead (ofWeyl w) = PhysicalFieldSymbol.lead w) : s.lead = t.lead :=
  fraction_lead_ext fun w => (hs w).trans (ht w).symm

#print axioms exists_symbol
#print axioms unique_lead
end
end RankTwoAudit.FractionFieldSymbol
