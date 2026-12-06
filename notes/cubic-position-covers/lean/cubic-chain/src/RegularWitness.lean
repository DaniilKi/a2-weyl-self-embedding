import WeylSpecialization
import PoissonWords
import AlgebraicAnalysis.Ore.RightDivision
import Mathlib.Algebra.Ring.Regular

namespace BirationalBridge
open Polynomial AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreDivision
noncomputable section

/-- Keeping the highest PBW scalar invertible makes an evaluated
denominator right-regular even over a nonreduced coefficient ring. -/
theorem regular_of_unit_corner {R : Type*} [CommRing R] [Nontrivial R] (q : R[X][X])
    (unit : IsUnit q.leadingCoeff.leadingCoeff) : IsRightRegular (normalForm (polyDeriv R) q) := by
  have qn : q≠0 := fun e => unit.ne_zero (by simp [e])
  have reg : IsRightRegular q.leadingCoeff := isRightRegular_of_non_zero_divisor _ (by
    intro a h
    apply leadingCoeff_eq_zero.mp
    apply unit.mul_left_injective
    simp [← coeff_mul_degree_add_degree,h])
  apply isRightRegular_of_non_zero_divisor
  intro a h
  obtain ⟨w,rfl⟩ := normalForm_surjective (polyDeriv R) a
  by_contra nz
  have wn : w≠0 := fun e => nz (by rw [e,normalForm_zero])
  rw [← normalForm_mul,← normalForm_zero (polyDeriv R)] at h
  have zero := normalForm_injective _ h
  have top := CubicOreProduct.coefficient_top (polyDeriv R) w q wn qn
  rw [zero,coeff_zero] at top
  exact (leadingCoeff_ne_zero.mpr wn) (reg (by simpa using top.symm))

private theorem commute_of_witness {A : Type*} [Ring A] {t a b c : A}
    (eqn : t*b=a) (reg : IsRightRegular b) (ca : Commute c a) (cb : Commute c b) :
    Commute c t := by
  apply reg
  change c*t*b = t*c*b
  rw [mul_assoc,eqn,mul_assoc,cb.eq,← mul_assoc,eqn,ca.eq]

/-- The retained right inverse word for a target generator t forces both
Frobenius outputs to commute with t before passing to a residue field.
No Weyl Azumaya theorem is needed for this birational specialization. -/
theorem frobenius_commutes_of_right_words {S A : Type*} [CommRing S] [Ring A] [Algebra S A]
    (p : ℕ) (pos : 0<p) (zero : (p:A)=0) (u v t : A) (pair : v*u-u*v=1)
    (z : Fin 2 → A) (zu : z 0=u) (zv : z 1=v) (a b : TwoWords S)
    (eqn : t * FreeAlgebra.lift S z b = FreeAlgebra.lift S z a)
    (reg : IsRightRegular (FreeAlgebra.lift S z b)) :
    Commute (u^p) t ∧ Commute (v^p) t := by
  have power (y x : A) (h : y*x-x*y=1) : Commute y (x^p) := by
    have hp : p-1+1=p := by omega
    have br := OreAmbient.commutator_pow_succ y x h (p-1)
    rw [hp,nsmul_eq_mul,zero,zero_mul] at br
    exact sub_eq_zero.mp br
  have uv := (power v u pair).symm
  have vu : Commute (v^p) u := by
    have h := (power (-u) v (by rw [← pair]; noncomm_ring)).symm.neg_right
    simpa using h
  let E := FreeAlgebra.lift S z
  have allWords (c : A) (cu : Commute c u) (cv : Commute c v) (w : TwoWords S) : Commute c (E w) := by
    apply FreeAlgebra.induction (R := S) (X := Fin 2) (motive := fun w => Commute c (E w))
    · intro s
      rw [E.commutes]
      exact (Algebra.commutes s c).symm
    · intro j
      fin_cases j
      · simpa [E,zu] using cu
      · simpa [E,zv] using cv
    · intro x y cx cy
      rw [map_mul]; exact cx.mul_right cy
    · intro x y cx cy
      rw [map_add]; exact cx.add_right cy
  have left := allWords (u^p) ((Commute.refl u).pow_left p) uv
  have right := allWords (v^p) vu ((Commute.refl v).pow_left p)
  exact ⟨commute_of_witness eqn reg (left a) (left b),commute_of_witness eqn reg (right a) (right b)⟩

universe u

/-- Spread fixed ordinary inverse words integrally so their evaluated
denominators remain right-regular under *any* nontrivial base change.
This includes the intermediate ring modulo p, before residue evaluation. -/
theorem regular_word_model {K : Type u} [Field K] {n m : ℕ} (c : Fin n → K)
    (b : Fin m → MarkedWords n) (nz : ∀ j, evalWords c (b j)≠0) :
    ∃ (A : Subalgebra ℤ K), Algebra.FiniteType ℤ A ∧ ∃ u : Fin n → A,
      (∀ j, (u j : K)=c j) ∧
      (∀ v w, evalWords c v=evalWords c w → evalWords u v=evalWords u w) ∧
      ∀ {T : Type u} [CommRing T] [Nontrivial T] (f : A →+* T) (j : Fin m),
        IsRightRegular (evalWords (fun l => f (u l)) (b j)) := by
  classical
  choose Q eqQ using fun j => normalForm_surjective (polyDeriv K) (evalWords c (b j))
  let lead (j : Fin m) := (Q j).leadingCoeff.leadingCoeff
  have ln (j : Fin m) : lead j≠0 := leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr
    (fun h => nz j (by rw [← eqQ,h,normalForm_zero])))
  let A := Algebra.adjoin ℤ (Set.range c ∪ Set.range (fun j => (lead j)⁻¹))
  let u' (j : Fin n) : A := ⟨c j,Algebra.subset_adjoin (Or.inl ⟨j,rfl⟩)⟩
  let i := A.val.toRingHom
  have inc (w : MarkedWords n) : changeCoeffs i (evalWords u' w)=evalWords c w := eval_base_change i u' w
  refine ⟨A,Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).union (Set.finite_range _)),
    u',fun _ => rfl,fun v w h => (changeCoeffs_injective i Subtype.val_injective)
      ((inc v).trans (h.trans (inc w).symm)),?_⟩
  intro T _ _ f j
  obtain ⟨q,eq⟩ := normalForm_surjective (polyDeriv A) (evalWords u' (b j))
  have mapQ : q.map (mapRingHom i)=Q j := normalForm_injective _ (by
    rw [← changeCoeffs_normal,eq,inc,eqQ])
  have lc : i q.leadingCoeff.leadingCoeff=lead j := by
    change _=(Q j).leadingCoeff.leadingCoeff
    rw [← mapQ,leadingCoeff_map_of_injective (Polynomial.map_injective i Subtype.val_injective)]
    exact (leadingCoeff_map_of_injective Subtype.val_injective _).symm
  let inv : A := ⟨(lead j)⁻¹,Algebra.subset_adjoin (Or.inr ⟨j,rfl⟩)⟩
  have unit : IsUnit q.leadingCoeff.leadingCoeff := IsUnit.of_mul_eq_one inv (Subtype.ext (by
    change i q.leadingCoeff.leadingCoeff * (lead j)⁻¹=1
    rw [lc,mul_inv_cancel₀ (ln j)]))
  have inner := leadingCoeff_map_of_leadingCoeff_ne_zero f (unit.map f).ne_zero
  have nzInner : (mapRingHom f) q.leadingCoeff≠0 := leadingCoeff_ne_zero.mp (inner ▸ (unit.map f).ne_zero)
  rw [← eval_base_change,← eq,changeCoeffs_normal]
  apply regular_of_unit_corner
  rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ nzInner]
  change IsUnit ((q.leadingCoeff.map f).leadingCoeff)
  rw [inner]
  exact unit.map f

end
end BirationalBridge

#print axioms BirationalBridge.regular_of_unit_corner
#print axioms BirationalBridge.frobenius_commutes_of_right_words
#print axioms BirationalBridge.regular_word_model
