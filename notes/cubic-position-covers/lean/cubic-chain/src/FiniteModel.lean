import SpreadRows
import Mathlib.Algebra.Polynomial.Lifts

namespace BirationalBridge
open Polynomial AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreDivision
noncomputable section
universe u

/-- Any finite list of ordinary polynomial differential operators, together
with a prescribed finite list of scalars, descends to a single finite-type
integer subalgebra of its characteristic-zero coefficient field. -/
theorem finite_model {K : Type u} [Field K] {n : ℕ} (w : Fin n → IntegralWeyl K)
    (extra : Finset K) :
    ∃ (A : Subalgebra ℤ K), Algebra.FiniteType ℤ A ∧ (∀ x ∈ extra, x ∈ A) ∧
      ∃ v : Fin n → IntegralWeyl A, ∀ j, changeCoeffs A.val.toRingHom (v j) = w j := by
  classical
  choose P hp using fun j => normalForm_surjective (polyDeriv K) (w j)
  let scalars := Finset.univ.biUnion (fun j : Fin n => (P j).coeffs.biUnion Polynomial.coeffs)
  let A := Algebra.adjoin ℤ ((extra ∪ scalars : Finset K) : Set K)
  refine ⟨A, Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet _),
    fun x hx => Algebra.subset_adjoin (Finset.mem_union_left _ hx), ?_⟩
  have lift (j : Fin n) : ∃ q : A[X][X], q.map (mapRingHom A.val.toRingHom) = P j := by
    apply (mem_lifts _).mp
    apply (lifts_iff_coeffs_subset_range _).mpr
    intro a ha
    apply (mem_lifts _).mp
    apply (lifts_iff_coeffs_subset_range _).mpr
    intro x hx
    have inc : x ∈ scalars := Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨a,ha,hx⟩⟩
    exact ⟨⟨x,Algebra.subset_adjoin (Finset.mem_union_right _ inc)⟩,rfl⟩
  choose q hq using lift
  exact ⟨fun j => normalForm _ (q j),fun j => by rw [changeCoeffs_normal,hq,hp]⟩

theorem changeCoeffs_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (fi : Function.Injective f) : Function.Injective (changeCoeffs f) := by
  intro a b h
  obtain ⟨a,rfl⟩ := normalForm_surjective (polyDeriv R) a
  obtain ⟨b,rfl⟩ := normalForm_surjective (polyDeriv R) b
  rw [changeCoeffs_normal,changeCoeffs_normal] at h
  apply congrArg (normalForm (polyDeriv R))
  exact Polynomial.map_injective (mapRingHom f) (Polynomial.map_injective f fi)
    (normalForm_injective _ h)

end
end BirationalBridge

#print axioms BirationalBridge.finite_model
#print axioms BirationalBridge.changeCoeffs_injective
