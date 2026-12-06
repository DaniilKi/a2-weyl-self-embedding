import PhysicalIndex

/-!
# Fidelity of the division-ring layer (Paper 01, sections on the index)

Dictionary: `F` (Lean: `LeftFractionsᵐᵒᵖ`, the opposite of the Ore localisation of `Wᵐᵒᵖ` at its nonzero elements) is the
division ring of fractions `Frac A_2(C)`; `ofWeyl : W → F` is the inclusion `A_2(C) ⊂ Frac A_2(C)`;
`phiFraction : F → F` is the extension of `Phi`, and `phiFraction_extends` says it restricts to `Phi`.
The paper's "index" is the dimension of `F` as a module over the subfield `phiFraction.range` on the right
(through `phiFraction.op`) and on the left (through `phiFraction`); `PhysicalIndex.indices` computes both as 4.
Added here: injectivity of `ofWeyl` (the Lean ring `F` really contains `A_2(C)`), and the statements under the paper's names.
-/

open RankTwo RankTwo.Fractions AlgebraicAnalysis AlgebraicAnalysis.Weyl

namespace RankTwoAudit.FidelityFractions
noncomputable section

theorem ofWeyl_injective : Function.Injective ofWeyl := by
  letI := Simplicity.isSimpleRing_weylAlg ℂ 2
  exact ofWeyl.injective

/-- `Phi` is the restriction of the extension `phiFraction` to `A_2(C) ⊂ F`, and `phiFraction` is injective. -/
theorem extension_of_phi :
    (∀ x : W, phiFraction (ofWeyl x) = ofWeyl (phi x)) ∧ Function.Injective phiFraction :=
  ⟨phiFraction_extends, phiFraction_injective⟩

/-- Paper 01, Theorem (index): `F` has dimension 4 over `phiFraction.range` on both sides, and no unital
subring lies strictly between the image and `F`. -/
theorem paper_index_statement :
    (@Module.finrank Fᵐᵒᵖ F _ _ (Module.compHom F phiFraction.op) = 4 ∧
      @Module.finrank F F _ _ (Module.compHom F phiFraction) = 4) ∧
    (∀ U : Subring F, phiFraction.range ≤ U → U = phiFraction.range ∨ U = ⊤) :=
  ⟨RankTwoAudit.PhysicalIndex.indices, fun U h => RankTwoAudit.PhysicalIndex.no_intermediate U h⟩

end
end RankTwoAudit.FidelityFractions

#print axioms RankTwoAudit.FidelityFractions.ofWeyl_injective
#print axioms RankTwoAudit.FidelityFractions.extension_of_phi
#print axioms RankTwoAudit.FidelityFractions.paper_index_statement
