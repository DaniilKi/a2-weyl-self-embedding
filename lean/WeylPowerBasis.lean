import WeylFractions
import QuarticTransfer

/-! The translated-power-basis theorem for RankTwo.phi, reduced to the
noncommutative division-ring inputs of §§4–5. This is a conditional theorem:
no instance of WeylSymbolData is asserted by this module. -/
namespace RankTwo.Fractions
open Module PowerBasisTransfer
noncomputable section

/-- In the paper the three transcendental coordinates are r, p and v, in
that order. RatFunc.X in the coefficient field below represents p. -/
abbrev CoefficientField := RatFunc ℂ
local instance : Field CoefficientField := RatFunc.instField ℂ
abbrev ParameterField := RatFunc CoefficientField
local instance : Field ParameterField := RatFunc.instField CoefficientField
abbrev SymbolField := RatFunc ParameterField
local instance : Field SymbolField := RatFunc.instField ParameterField
abbrev BaseSymbolField : IntermediateField ParameterField SymbolField :=
  IntermediateField.adjoin _ {QuarticSymbol.value (RatFunc.X : ParameterField)}

/-- Pin the scalar actions explicitly: using the ordinary action of F on
itself here would incorrectly give dimension one. -/
abbrev RightBasis := @Basis (Fin 4) Fᵐᵒᵖ F _ _ (Module.compHom F phiFraction.op)
abbrev LeftBasis := @Basis (Fin 4) F F _ _ (Module.compHom F phiFraction)
abbrev imageLeftDimension := @finrank F F _ _ (Module.compHom F phiFraction)

structure WeylSymbolData where
  symbol : Symbol F SymbolField
  scalar (j : F) : symbol.lead (phiFraction j) ∈ BaseSymbolField
  symbolZ : symbol.lead fibreZ = RatFunc.X
  rightBasis : RightBasis
  rightBasis_apply (i : Fin 4) : rightBasis i = fibreZ ^ (i : ℕ)
  leftDimension : imageLeftDimension = 4

/-- For the actual localized Weyl embedding. A proof of the input record
remains necessary for an unconditional Lean certificate. -/
theorem weylTranslatedPowerBases (data : WeylSymbolData) (u : F)
    (hu : u ∉ Set.range phiFraction) :
    letI := Module.compHom F phiFraction
    letI := Module.compHom F phiFraction.op
    let h := u - phiFraction (data.rightBasis.repr u 0).unop
    ∃ (br : RightBasis) (bl : LeftBasis),
      (∀ i, br i = h ^ (i : ℕ)) ∧ (∀ i, bl i = br i) := by
  let := Module.compHom F phiFraction
  let := Module.compHom F phiFraction.op
  apply QuarticTransfer.translated (RatFunc.X : ParameterField) RatFunc.X_ne_zero
    phiFraction data.symbol data.scalar data.rightBasis _ _ data.leftDimension u hu
  · simpa using data.rightBasis_apply 0
  · intro i
    rw [data.rightBasis_apply,map_pow,data.symbolZ]

#print axioms weylTranslatedPowerBases
end
end RankTwo.Fractions
