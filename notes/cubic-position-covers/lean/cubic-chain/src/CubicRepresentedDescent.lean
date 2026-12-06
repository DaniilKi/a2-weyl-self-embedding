import CubicOreDescent
import CubicPrincipalCoefficient

namespace CubicOreDescent
open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreDivision Polynomial
noncomputable section
variable {D : Type*} [DivisionRing D]

def polynomialRing (E : Subfield D) (V : D) : Subring D :=
  Subring.closure (insert V (E : Set D))

def divisionRing (E : Subfield D) (V : D) : Subfield D :=
  Subfield.closure (insert V (E : Set D))

def Stable (E : Subfield D) (V : D) := ∀ a ∈ E, V*a-a*V ∈ E

def restriction (E : Subfield D) (V : D) (h : Stable E V) : OreDivisionDerivation E where
  toFun a := ⟨V*a-a*V,h _ a.property⟩
  map_zero' := by apply Subtype.ext; change V*0-0*V=0; simp
  map_add' a b := by apply Subtype.ext; change V*(_+_)-(_+_)*V = _+_; noncomm_ring
  leibniz' a b := by apply Subtype.ext; change V*(_*_)-(_*_)*V = _*_+_*_; noncomm_ring

def ambient (E : Subfield D) (V : D) (h : Stable E V) : OreAmbient E D (restriction E V h) where
  embed := E.subtype
  x := V
  relation a := by change V*a = a*V+(V*a-a*V); abel

def evaluate (E : Subfield D) (V : D) (h : Stable E V) := oreLift _ (ambient E V h)

theorem evaluate_normal (E : Subfield D) (V : D) (h : Stable E V) (p : Polynomial E) :
    evaluate E V h (normalForm _ p) = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : D)*V^i := by
  rw [evaluate,oreLift_normalForm,OreAmbient.eval,Polynomial.sum_over_range _ (by simp)]
  rfl

theorem polynomialRing_eq_range (E : Subfield D) (V : D) (h : Stable E V) :
    polynomialRing E V = (evaluate E V h).range := by
  apply le_antisymm
  · apply Subring.closure_le.mpr
    rintro a (rfl | ha)
    · exact ⟨normalVariable _,oreLift_variable ..⟩
    · exact ⟨normalCoefficient _ (⟨a,ha⟩ : E),oreLift_coefficient ..⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨p,rfl⟩ := normalForm_surjective _ z
    rw [evaluate_normal]
    apply Subring.sum_mem
    intro i _
    exact Subring.mul_mem _ (Subring.subset_closure (Set.mem_insert_of_mem _ (p.coeff i).property))
      (Subring.pow_mem _ (Subring.subset_closure (Set.mem_insert _ _)) _)

theorem evaluate_faithful [CharZero D] (E : Subfield D) (V u : D) (h : Stable E V)
    (unit : V*u-u*V = 1) (scalar : ∀ a ∈ E, Commute a u) : Function.Injective (evaluate E V h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨p,rfl⟩ := normalForm_surjective _ z
  by_contra! nz
  have hp : p ≠ 0 := fun eqn => nz (by rw [eqn,normalForm_zero])
  have H := congrArg (CubicPrincipalCoefficient.diff u p.natDegree) hz
  rw [evaluate_normal,CubicPrincipalCoefficient.principal u V 1 unit
    (show CubicPrincipalCoefficient.bracket u 1 = 0 by change 1*u-u*1=0; simp) _
    (fun i => sub_eq_zero.mpr (scalar _ (p.coeff i).property).eq),map_zero,one_pow,nsmul_eq_mul,mul_one] at H
  have lead : (p.coeff p.natDegree : D) ≠ 0 := fun eqn => (leadingCoeff_ne_zero.mpr hp) (Subtype.ext eqn)
  exact mul_ne_zero lead (by exact_mod_cast Nat.factorial_ne_zero p.natDegree) H

/-- Passing to fractions of target operators cannot produce new finite
source operators. Both rings use the same momentum, normalized by [V,u]=1. -/
theorem represented_intersection [CharZero D] {E F : Subfield D} (incl : F ≤ E) (V u : D)
    (hE : Stable E V) (hF : Stable F V) (unit : V*u-u*V=1) (comm : ∀ a ∈ E, Commute a u)
    (z : D) (finite : z ∈ polynomialRing E V) (target : z ∈ divisionRing F V) :
    z ∈ polynomialRing F V := by
  let f := Subfield.inclusion incl
  let dF := restriction F V hF
  let dE := restriction E V hE
  have compat (a : F) : f (dF a) = dE (f a) := rfl
  let ext := extend dF dE f compat
  let ι := evaluate E V hE
  rw [polynomialRing_eq_range E V hE] at finite
  obtain ⟨s,rfl⟩ := finite
  obtain ⟨p,rfl⟩ := normalForm_surjective _ s
  have cover : divisionRing F V ≤ Subfield.closure (Set.range (ι.comp ext)) := by
    apply Subfield.closure_mono
    rintro x (rfl | hx)
    · refine ⟨normalVariable dF,?_⟩
      change ι (oreLift _ _ (normalVariable _)) = _
      rw [oreLift_variable]
      exact oreLift_variable .. 
    · refine ⟨normalCoefficient dF (⟨x,hx⟩ : F),?_⟩
      change ι (oreLift _ _ (normalCoefficient _ _)) = _
      rw [oreLift_coefficient]
      exact oreLift_coefficient .. 
  obtain ⟨q,eqn⟩ := (division_intersection dF dE f compat ι (evaluate_faithful E V u hE unit comm) p).mp (cover target)
  rw [← eqn,polynomialRing_eq_range F V hF]
  refine ⟨normalForm dF q,?_⟩
  rw [evaluate_normal,evaluate_normal,natDegree_map_eq_of_injective f.injective]
  exact Finset.sum_congr rfl (fun i _ => by rw [coeff_map]; rfl)

end
end CubicOreDescent
