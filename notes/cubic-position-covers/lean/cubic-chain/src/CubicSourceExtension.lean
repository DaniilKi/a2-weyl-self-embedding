import CubicGermMomentum
import CubicGermHomExt

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis OreDivision OreAssociativity CubicOreDescent PowerSeries CubicScaledOre CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

namespace SourceGerm
attribute [-instance] positionFieldComm
set_option maxHeartbeats 350000
variable (c : SourceGerm K)

private def genericTarget : OreAmbient regularPositions (NormalOre sourceDerivation) coefficientDerivation where
  embed := (normalCoefficient _).comp positionInclusion
  x := normalVariable _
  relation b := by
    change normalVariable _ * normalCoefficient _ (positionInclusion b) =
      normalCoefficient _ (positionInclusion b)*normalVariable _+normalCoefficient _ (positionInclusion (coefficientDerivation b))
    rw [normalVariable_mul_coefficient,source_regular]

def extendChart : NormalOre coefficientDerivation →+* NormalOre sourceDerivation := oreLift _ genericTarget

theorem extendChart_coeff (b : regularPositions) :
    extendChart (normalCoefficient _ b) = normalCoefficient _ (positionInclusion b) := oreLift_coefficient ..
theorem extendChart_var : extendChart (normalVariable _) = normalVariable _ := oreLift_variable ..

abbrev globalEval := CubicOreDescent.evaluate positionField genericDerivative source_stable

theorem globalEval_coeff (b : positionField) : globalEval (normalCoefficient _ b) = b.val := oreLift_coefficient ..
theorem globalEval_var : globalEval (normalVariable _) = genericDerivative := oreLift_variable ..
private theorem chartEval_coeff (b : regularPositions) : evaluateChart (normalCoefficient _ b) = b.val := oreLift_coefficient ..
private theorem chartEval_var : evaluateChart (normalVariable _) = genericDerivative := oreLift_variable ..

theorem extension_evaluates : globalEval.comp extendChart = evaluateChart := by
  apply normal_hom_ext
  · intro b
    rw [RingHom.comp_apply,extendChart_coeff,globalEval_coeff,chartEval_coeff]
    exact Subring.coe_inclusion regularPositions_le b
  · rw [RingHom.comp_apply,extendChart_var,globalEval_var,chartEval_var]

theorem extendChart_realizes (P : longitudinal) : globalEval (extendChart (chartNormal P)) = embedChart P :=
  (DFunLike.congr_fun extension_evaluates _).trans (chartNormal_realizes P)

end SourceGerm
end
end CubicComponentBalance.Chart
