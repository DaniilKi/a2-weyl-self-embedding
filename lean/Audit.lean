import RankOneCheckpoint
import Iterates
import ImageCodimension
import LaurentChart

-- Re-read the built theorem in a separate Lean invocation.
example : ∃ F : AlgebraicAnalysis.Weyl.WeylAlg ℂ 2 →ₐ[ℂ] AlgebraicAnalysis.Weyl.WeylAlg ℂ 2,
    Function.Injective F ∧ ¬Function.Surjective F :=
  RankTwo.rankTwoCounterexample

#check RankTwo.rankTwoCounterexample
#print axioms RankTwo.not_onto
#print axioms RankTwo.commuteOperatorR
#print axioms RankTwo.transverseBracket
#print axioms RankTwo.LaurentChart.faithful
#print axioms RankTwo.LaurentChart.brackets_of_numerators
#print axioms RankTwo.OreTable.orderFourNumerator
#print axioms RankTwo.OreTable.orderSixNumerator
#print axioms RankTwo.OreTable.transverseNumerator
#print axioms RankTwo.OreTable.originalCanonicalPair
#print axioms RankTwo.check_sound
#print axioms RankTwo.rankTwoCounterexample

#check RankTwo.image_strictly_descends
#print axioms RankTwo.image_strictly_descends

#print axioms RankTwo.phiInfiniteCodimension
#print axioms RankTwo.successiveInfiniteCodimension

-- Both summands of PhaseVar 1 are covered, so either member may factor.
example (F : AlgebraicAnalysis.Weyl.WeylAlg ℂ 1 →ₐ[ℂ] AlgebraicAnalysis.Weyl.WeylAlg ℂ 1)
    (i : AlgebraicAnalysis.Weyl.PhaseVar 1) {u v : AlgebraicAnalysis.Weyl.WeylAlg ℂ 1}
    (hu : ∀ c : ℂ, u ≠ algebraMap ℂ _ c) (hv : ∀ c : ℂ, v ≠ algebraMap ℂ _ c)
    (h : F (AlgebraicAnalysis.Weyl.generator ℂ 1 i) = u * v) : ¬ Function.Surjective F :=
  RankTwo.not_onto_of_generator_factors F i hu hv h

#print axioms RankTwo.not_onto_of_generator_factors
#print axioms RankOneCheckpoint.of_factored_pair
