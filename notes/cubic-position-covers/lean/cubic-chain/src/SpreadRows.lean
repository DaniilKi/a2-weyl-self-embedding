import GoodPrime
import CubicOreProduct
import Mathlib.Algebra.Polynomial.Derivative

namespace BirationalBridge
open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreDivision Polynomial
noncomputable section
universe u

/-- Normal-form affine Weyl algebra over any commutative coefficient ring,
including finite-type integral models. -/
def polyDeriv (R : Type*) [CommRing R] : OreDivisionDerivation R[X] where
  toFun := derivative
  map_zero' := derivative_zero
  map_add' _ _ := derivative_add
  leibniz' _ _ := by rw [derivative_mul]; ring

abbrev IntegralWeyl (R : Type*) [CommRing R] := NormalOre (polyDeriv R)

variable {R S : Type*} [CommRing R] [CommRing S]

def changeCoeffs (f : R →+* S) : IntegralWeyl R →+* IntegralWeyl S :=
  oreLift (polyDeriv R)
    { embed := (normalCoefficient (polyDeriv S)).comp (Polynomial.mapRingHom f)
      x := normalVariable (polyDeriv S)
      relation a := by
        change normalVariable _ * normalCoefficient _ (a.map f) =
          normalCoefficient _ (a.map f)*normalVariable _ + normalCoefficient _ (a.derivative.map f)
        rw [normalVariable_mul_coefficient]
        exact congrArg (_ + ·) (congrArg (normalCoefficient (polyDeriv S)) (derivative_map a f)) }

theorem changeCoeffs_normal (f : R →+* S) (P : R[X][X]) :
    changeCoeffs f (normalForm (polyDeriv R) P) =
      normalForm (polyDeriv S) (P.map (Polynomial.mapRingHom f)) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => rw [normalForm_add,map_add,Polynomial.map_add,normalForm_add,ha,hb]
  | monomial n a =>
    rw [Polynomial.map_monomial,normalForm_monomial,normalForm_monomial,map_mul,map_pow]
    unfold changeCoeffs
    rw [oreLift_coefficient,oreLift_variable]
    rfl

/-- One scalar guards the nonzero normal operator under every specialization. -/
theorem row_guard (w : IntegralWeyl R) (wn : w≠0) :
    ∃ a : R, a≠0 ∧ ∀ {S : Type u} [CommRing S] (f : R →+* S), f a≠0 → changeCoeffs f w≠0 := by
  obtain ⟨q,rfl⟩ := normalForm_surjective (polyDeriv R) w
  have qn : q≠0 := fun h => wn (by rw [h,normalForm_zero])
  let d := q.natDegree
  let a := (q.coeff d).leadingCoeff
  have qd : q.coeff d≠0 := leadingCoeff_ne_zero.mpr qn
  refine ⟨a,leadingCoeff_ne_zero.mpr qd,?_⟩
  intro T _ f ha hz
  rw [changeCoeffs_normal,← normalForm_zero (polyDeriv T)] at hz
  have zero := normalForm_injective _ hz
  have e := congrArg (fun t : T[X][X] => (t.coeff d).coeff (q.coeff d).natDegree) zero
  simp only [coeff_map,coeff_zero] at e
  change ((q.coeff d).map f).coeff (q.coeff d).natDegree = 0 at e
  rw [coeff_map] at e
  exact ha e

/-- With an integral PBW model, one geometric prime retains *all* chosen
nonzero Ore denominators, a scalar guard, and all polynomial identities. -/
theorem good_prime_for_rows {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] {n : ℕ} (w : Fin n → IntegralWeyl R)
    (nz : ∀ j, w j≠0) (s : R) (sn : s≠0) (N : ℕ) :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (p : ℕ) (_ : CharP k p),
      p.Prime ∧ N<p ∧ ∃ f : R →+* k, f s≠0 ∧ ∀ j, changeCoeffs f (w j) ≠ 0 := by
  classical
  choose a an detect using fun j => row_guard.{u} (w j) (nz j)
  obtain ⟨k,fld,alg,p,pc,pr,large,f,h⟩ :=
    geometric_good_prime R (s * ∏ j, a j) (mul_ne_zero sn (Finset.prod_ne_zero_iff.mpr (fun j _ => an j))) N
  rw [map_mul,map_prod] at h
  refine ⟨k,fld,alg,p,pc,pr,large,f,(mul_ne_zero_iff.mp h).1,fun j => detect j f ?_⟩
  exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2) j (Finset.mem_univ j)

end
end BirationalBridge

#print axioms BirationalBridge.good_prime_for_rows
