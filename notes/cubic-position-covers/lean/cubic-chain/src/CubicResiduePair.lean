import AlgebraicAnalysis.Weyl.Simplicity
import AlgebraicAnalysis.Weyl.Universal

namespace CubicComponentBalance
open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Universal

variable (K : Type*) [Field K] [CharZero K]
variable {A : Type*} [Ring A] [Algebra K A]

private def pairGenerators (P Q : A) : Fin 1 ⊕ Fin 1 → A
  | .inl _ => P
  | .inr _ => Q

/-- A regular Weyl pair can be specialized through any component ring map.
The resulting representation of the residue Weyl algebra has zero kernel. -/
theorem residue_pair_faithful {B : Type*} [Ring B] [Nontrivial B] [Algebra K B]
    (reduce : A →ₐ[K] B) (P Q : A) (bracket : Q*P-P*Q = 1) :
    ∃ f : WeylAlg K 1 →ₐ[K] B, Function.Injective f ∧
      f (generator K 1 (.inl 0)) = reduce P ∧
      f (generator K 1 (.inr 0)) = reduce Q := by
  have forward : reduce Q * reduce P - reduce P * reduce Q = 1 := by
    simpa using congrArg reduce bracket
  have backward : reduce P * reduce Q - reduce Q * reduce P = -1 := by
    rw [← forward, neg_sub]
  let z := pairGenerators (reduce P) (reduce Q)
  have rel (i j : Fin 1 ⊕ Fin 1) :
      ringCommutator (z i) (z j) = algebraMap K B (Matrix.J (Fin 1) K i j) := by
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [z, pairGenerators, ringCommutator, Matrix.J, forward, backward]
  let f : WeylAlg K 1 →ₐ[K] B := freeWeylLift _ z rel
  letI := Simplicity.isSimpleRing_weylAlg K 1
  exact ⟨f, f.toRingHom.injective, freeWeylLift_generator _ z rel _, freeWeylLift_generator _ z rel _⟩

end CubicComponentBalance
