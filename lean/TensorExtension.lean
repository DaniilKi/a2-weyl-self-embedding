import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Proper self-embeddings of A_n, n >= 2, from the one of A_2 (extension to paper 01)

Abstract statement (any field K, any K-algebras): if `f : B -> B'` is an injective, non-surjective
K-algebra homomorphism and `C` is a nonzero K-algebra, then `f (x) id : B (x) C -> B' (x) C` is injective and
not surjective.  With `B = B' = A_2(K)`, `C = A_k(K)` and the classical isomorphism `A_2 (x) A_k = A_{2+k}`
(NOT formalised here: it is the standard identification of the Weyl algebra on 2+k pairs with the tensor
product of Weyl algebras on 2 and k pairs) this gives a proper self-embedding of `A_{2+k}` for every `k >= 0`.
Pure Lean/Mathlib, no model of the Weyl algebra.
-/

open TensorProduct

namespace TensorExtension

variable {K B B' C : Type*} [Field K] [Ring B] [Ring B'] [Ring C]
  [Algebra K B] [Algebra K B'] [Algebra K C]

theorem tensor_map_injective (f : B →ₐ[K] B') (hi : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id K C)) := by
  have h : (Algebra.TensorProduct.map f (AlgHom.id K C)).toLinearMap =
      LinearMap.rTensor C f.toLinearMap := by
    apply TensorProduct.ext'
    intro b c
    rfl
  have h2 : Function.Injective (LinearMap.rTensor C f.toLinearMap) :=
    Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hi
  intro a b hab
  apply h2
  rw [← h]
  exact hab

theorem tensor_map_not_surjective [Nontrivial C] (f : B →ₐ[K] B') (hs : ¬ Function.Surjective f) :
    ¬ Function.Surjective (Algebra.TensorProduct.map f (AlgHom.id K C)) := by
  intro hsurj
  apply hs
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K C)
    (LinearMap.ker_eq_bot.mpr (algebraMap K C).injective)
  have hl1 : l 1 = 1 := by
    have := LinearMap.congr_fun hl 1
    simpa using this
  let phi : B' ⊗[K] C →ₗ[K] B' := (TensorProduct.rid K B').toLinearMap ∘ₗ LinearMap.lTensor B' l
  let psi : B ⊗[K] C →ₗ[K] B := (TensorProduct.rid K B).toLinearMap ∘ₗ LinearMap.lTensor B l
  have key : ∀ t : B ⊗[K] C, phi (Algebra.TensorProduct.map f (AlgHom.id K C) t) = f (psi t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [phi, psi]
    | add a b ha hb => simp only [map_add, ha, hb]
  intro b'
  obtain ⟨t, ht⟩ := hsurj (b' ⊗ₜ[K] (1 : C))
  refine ⟨psi t, ?_⟩
  rw [← key, ht]
  simp [phi, hl1]

end TensorExtension

#print axioms TensorExtension.tensor_map_injective
#print axioms TensorExtension.tensor_map_not_surjective
