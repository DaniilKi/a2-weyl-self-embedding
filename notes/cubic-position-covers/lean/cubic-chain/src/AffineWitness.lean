import CubicOreFractions
import CubicResiduePair

namespace BirationalBridge
open AlgebraicAnalysis AlgebraicAnalysis.Weyl CubicComponentBalance
noncomputable section
variable {K D : Type*} [Field K] [CharZero K] [DivisionRing D]
abbrev Affine (K : Type*) [Field K] := WeylAlg K 1

/-- The image division algebra, with the entire coefficient field retained. -/
def pairField (i : Affine K →+* D) (P Q : Affine K) : Subfield D :=
  Subfield.closure (insert (i P) (insert (i Q) (Set.range (i.comp (algebraMap K (Affine K))))))

/-- LT (4.0.8), obtained from division generation by the two actual polynomial
operators. The ring embedding into the chosen fraction ambient can be arbitrary. -/
theorem affine_pair_witnesses (i : Affine K →+* D) (hi : Function.Injective i)
    (P Q : Affine K) (unit : Q*P-P*Q=1)
    (birational : ∀ x : Affine K, i x ∈ pairField i P Q) :
    ∃ φ : Affine K →ₐ[K] Affine K, Function.Injective φ ∧
      φ (generator K 1 (.inl 0)) = P ∧ φ (generator K 1 (.inr 0)) = Q ∧
      ∀ x : Affine K, ∃ a b, b ≠ 0 ∧ x * φ b = φ a := by
  obtain ⟨φ,faith,hP,hQ⟩ := residue_pair_faithful K (AlgHom.id K _) P Q unit
  refine ⟨φ,faith,hP,hQ,?_⟩
  let f := i.comp φ.toRingHom
  have incl : pairField i P Q ≤ Subfield.closure (Set.range f) := by
    apply Subfield.closure_mono
    rintro t (rfl | rfl | ⟨c,rfl⟩)
    · exact ⟨_,congrArg i hP⟩
    · exact ⟨_,congrArg i hQ⟩
    · exact ⟨_,congrArg i (φ.commutes c)⟩
  let := BernsteinSymbol.isNoetherian_right K 1
  intro x
  obtain ⟨a,b,hb,h⟩ := clear_division_closure f (hi.comp faith)
    OreRightIntersection.rightOreCondition_of_isNoetherian (incl (birational x))
  refine ⟨a,b,hb,hi ?_⟩
  rw [map_mul]
  exact h

omit [CharZero K] in
/-- Membership of a coordinate reduces to right divisibility in the *source*
Weyl algebra, for any one denominator witness. -/
theorem mem_range_iff_right_multiple {φ : Affine K →ₐ[K] Affine K}
    (inj : Function.Injective φ) {x a b : Affine K} (hb : b ≠ 0) (h : x * φ b = φ a) :
    x ∈ φ.range ↔ ∃ c : Affine K, a = c*b := by
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c,inj (h.symm.trans (φ.map_mul _ _).symm)⟩
  · rintro ⟨c,rfl⟩
    refine ⟨c,?_⟩
    rw [map_mul] at h
    exact mul_right_cancel₀ (fun h0 => hb (inj (h0.trans φ.map_zero.symm))) h.symm

end
end BirationalBridge

#print axioms BirationalBridge.affine_pair_witnesses
#print axioms BirationalBridge.mem_range_iff_right_multiple
