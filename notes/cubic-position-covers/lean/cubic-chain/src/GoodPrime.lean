import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Tactic

namespace BirationalBridge
noncomputable section

private theorem int_jacobson : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases zero : P = ⊥
  · subst P
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨z,hz⟩ := (Ideal.mem_jacobson_iff.mp hx) (2*x)
    change z*(2*x)*x+z-1=0 at hz
    have e : z*(1+2*x*x)=1 := by linear_combination hz
    have unit := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right z e)
    change x=0
    rcases unit with h|h <;> nlinarith [sq_nonneg x]
  · let := hP.isMaximal zero
    exact Ideal.jacobson_eq_self_of_isMaximal

universe u
/-- One geometric reduction above any prescribed bound retains every factor
of a specified nonzero product in a finite-type characteristic-zero domain. -/
theorem geometric_good_prime (R : Type u) [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.FiniteType ℤ R] (s : R) (hs : s ≠ 0) (N : ℕ) :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (p : ℕ) (_ : CharP k p),
      p.Prime ∧ N < p ∧ ∃ f : R →+* k, f s ≠ 0 := by
  classical
  let := int_jacobson
  let := isJacobsonRing_of_finiteType (A := ℤ) (B := R)
  let t : R := (N.factorial : R)*s
  have tn : t ≠ 0 := mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero N) hs
  obtain ⟨M,hm,avoid⟩ : ∃ M : Ideal R, M.IsMaximal ∧ t ∉ M := by
    by_contra! h
    apply tn
    have mem : t ∈ (⊥ : Ideal R).jacobson := Ideal.mem_sInf.mpr (fun I hi => h I hi.2)
    rwa [IsJacobsonRing.out (inferInstance : IsJacobsonRing R) (Ideal.IsPrime.isRadical inferInstance)] at mem
  let := hm
  let F := R ⧸ M
  let : Field F := Ideal.Quotient.field M
  let : Algebra.FiniteType ℤ F := Algebra.FiniteType.trans (R := ℤ) (S := R) (A := F) inferInstance inferInstance
  let := finite_of_finite_type_of_isJacobsonRing ℤ F
  let p := ringChar F
  have positive : p ≠ 0 := by
    intro zero
    have : CharP F 0 := zero ▸ (inferInstance : CharP F p)
    let : CharZero F := CharP.charP_to_charZero F
    exact Int.not_isField (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ F) (Field.toIsField F))
  have prime := (CharP.char_is_prime_or_zero F p).resolve_right positive
  let q : R →+* F := Ideal.Quotient.mk M
  have qt : q t ≠ 0 := fun h => avoid (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have qn : (N.factorial : F) ≠ 0 := fun h => qt (by simp [t,q,h])
  have sn : q s ≠ 0 := fun h => qt (by simp [t,h])
  have bound : N<p := by
    by_contra! small
    exact qn ((CharP.cast_eq_zero_iff F p _).mpr (Nat.dvd_factorial prime.pos small))
  exact ⟨AlgebraicClosure F,inferInstance,inferInstance,p,inferInstance,prime,bound,
    (algebraMap F (AlgebraicClosure F)).comp q,
    fun h => sn ((algebraMap F (AlgebraicClosure F)).injective (h.trans (map_zero _).symm))⟩

end
end BirationalBridge

#print axioms BirationalBridge.geometric_good_prime
