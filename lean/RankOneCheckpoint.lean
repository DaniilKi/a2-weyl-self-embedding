import Obstruction
import AlgebraicAnalysis.Weyl.Universal

namespace RankOneCheckpoint

open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Universal

abbrev W := WeylAlg ℂ 1

/-- An exact polynomial Weyl pair with either member reducible gives a proper self-embedding. -/
theorem of_factored_pair (P Q u v : W) (br : P * Q - Q * P = 1)
    (hu : ∀ c : ℂ, u ≠ algebraMap ℂ W c) (hv : ∀ c : ℂ, v ≠ algebraMap ℂ W c)
    (factor : P = u * v ∨ Q = u * v) :
    ∃ F : W →ₐ[ℂ] W, F (generator ℂ 1 (.inl 0)) = Q ∧
      F (generator ℂ 1 (.inr 0)) = P ∧ Function.Injective F ∧ ¬ Function.Surjective F := by
  let z : PhaseVar 1 → W := Sum.elim (fun _ => Q) (fun _ => P)
  have negbr : Q * P - P * Q = -1 := by rw [← br]; abel
  have rel (i j : PhaseVar 1) :
      ringCommutator (z i) (z j) = algebraMap ℂ W (Matrix.J (Fin 1) ℂ i j) := by
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [z, ringCommutator, Matrix.J, br, negbr]
  let F := freeWeylLift _ z rel
  have h (i : PhaseVar 1) : F (generator ℂ 1 i) = z i := freeWeylLift_generator _ _ _ _
  have := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 1
  refine ⟨F, h (.inl 0), h (.inr 0), F.toRingHom.injective, ?_⟩
  rcases factor with hp | hq
  · exact RankTwo.not_onto_of_generator_factors F (.inr 0) hu hv ((h (.inr 0)).trans hp)
  · exact RankTwo.not_onto_of_generator_factors F (.inl 0) hu hv ((h (.inl 0)).trans hq)

#print axioms of_factored_pair
end RankOneCheckpoint
