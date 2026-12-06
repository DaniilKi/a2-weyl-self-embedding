import FiniteModel
import Mathlib.Algebra.FreeAlgebra

namespace BirationalBridge
open AlgebraicAnalysis.OreAssociativity Polynomial
noncomputable section
universe u

/-- Two distinguished letters are the actual position and derivative.
Other letters name finitely many coefficients of the fixed inverse words. -/
abbrev MarkedWords (n : ℕ) := FreeAlgebra ℤ (Fin 2 ⊕ Fin n)

private def markedLetter {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    Fin 2 ⊕ Fin n → IntegralWeyl R
  | .inl j => if j=0 then normalCoefficient (polyDeriv R) X else normalVariable (polyDeriv R)
  | .inr j => normalCoefficient (polyDeriv R) (C (c j))

def evalWords {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    MarkedWords n →ₐ[ℤ] IntegralWeyl R := FreeAlgebra.lift ℤ (markedLetter c)

theorem eval_base_change {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {n : ℕ} (c : Fin n → R) (a : MarkedWords n) :
    changeCoeffs f (evalWords c a) = evalWords (fun j => f (c j)) a := by
  have h : (changeCoeffs f).toIntAlgHom.comp (evalWords c) = evalWords (fun j => f (c j)) := by
    apply FreeAlgebra.hom_ext
    funext j
    rcases j with j|j
    · fin_cases j <;> simp [evalWords,markedLetter,changeCoeffs]
    · simp [evalWords,markedLetter,changeCoeffs]
  exact DFunLike.congr_fun h a

/-- All characteristic-zero equalities between fixed noncommutative words
survive at one arbitrarily large prime, together with finitely many
nonvanishings. Position, momentum and scalar letters retain their meanings. -/
theorem good_prime_for_weyl_words {K : Type u} [Field K] [CharZero K] {n m : ℕ}
    (c : Fin n → K) (b : Fin m → MarkedWords n) (nz : ∀ j, evalWords c (b j) ≠ 0) (N : ℕ) :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (p : ℕ) (_ : CharP k p),
      p.Prime ∧ N<p ∧ ∃ c' : Fin n → k,
      (∀ a v, evalWords c a = evalWords c v → evalWords c' a = evalWords c' v) ∧
      ∀ j, evalWords c' (b j)≠0 := by
  classical
  let A := Algebra.adjoin ℤ (Set.range c)
  let : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range c)
  let d : Fin n → A := fun j => ⟨c j,Algebra.subset_adjoin ⟨j,rfl⟩⟩
  let i := A.val.toRingHom
  have inc (a : MarkedWords n) : changeCoeffs i (evalWords d a) = evalWords c a :=
    eval_base_change i d a
  have nonzero (j : Fin m) : evalWords d (b j) ≠ 0 :=
    fun h => nz j (by rw [← inc,h,map_zero])
  obtain ⟨k,fld,ac,p,pc,pr,bound,f,_,valid⟩ :=
    good_prime_for_rows (fun j => evalWords d (b j)) nonzero 1 one_ne_zero N
  refine ⟨k,fld,ac,p,pc,pr,bound,fun j => f (d j),?_,fun j => ?_⟩
  · intro a v h
    rw [← inc, ← inc] at h
    rw [← eval_base_change,← eval_base_change]
    exact congrArg _ (changeCoeffs_injective i Subtype.val_injective h)
  · rw [← eval_base_change]
    exact valid j

end
end BirationalBridge

#print axioms BirationalBridge.good_prime_for_weyl_words
