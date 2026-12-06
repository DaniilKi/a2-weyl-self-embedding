import CubicPrincipalCoefficient
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Tactic

namespace BirationalBridge
open CubicPrincipalCoefficient
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private theorem coeff_left (u a : A) (ha : bracket u a = 0) (n : ℕ) (b : A) :
    diff u n (a*b) = a*diff u n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bracket u (diff u n (a*b)) = a*bracket u (diff u n b)
    rw [ih]
    have comm : a*u = u*a := sub_eq_zero.mp ha
    change _*u-u*(_*_) = a*(_*u-u*_)
    rw [← mul_assoc u a _, ← comm]
    noncomm_ring

/-- Integration with one Weyl slice inside a stable coefficient subalgebra.
The factorial condition is valid for orders less than the residue characteristic. -/
theorem mem_of_nilpotent_bracket (S T : Subalgebra K A) (u d : A)
    (hd : bracket u d = 1) (ds : d ∈ S) (dt : d ∈ T)
    (stable : ∀ a ∈ T, bracket u a ∈ T)
    (constants : ∀ a ∈ T, bracket u a = 0 → a ∈ S)
    (n : ℕ) (units : ∀ j ≤ n, (j.factorial : K) ≠ 0)
    (x : A) (xt : x ∈ T) (nil : diff u (n+1) x = 0) : x ∈ S := by
  induction n generalizing x with
  | zero => exact constants x xt nil
  | succ n ih =>
    let j := n+1
    let t := diff u j x
    have allT (m : ℕ) : diff u m x ∈ T := by
      induction m with
      | zero => exact xt
      | succ m h => exact stable _ h
    have tz : bracket u t = 0 := nil
    let a := ((j.factorial : K)⁻¹) • t
    have az : bracket u a = 0 := by
      change _ • t * u - u * (_ • t) = 0
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      change _ • bracket u t = 0
      rw [tz,smul_zero]
    have aT : a ∈ T := T.smul_mem (allT j) _
    have aS : a ∈ S := S.smul_mem (constants t (allT j) tz) _
    have strip : diff u j (a*d^j) = t := by
      rw [coeff_left _ _ az, (power_diagonal u d 1 hd (by simp [bracket]) j).1, one_pow,
        nsmul_eq_mul, mul_one]
      change a * (j.factorial : A) = t
      rw [← map_natCast (algebraMap K A), ← Algebra.commutes, ← Algebra.smul_def]
      change (j.factorial : K) • ((j.factorial : K)⁻¹ • t) = t
      rw [smul_smul, mul_inv_cancel₀ (units j le_rfl), one_smul]
    have small : diff u (n+1) (x-a*d^j) = 0 := by
      rw [map_sub,strip]
      exact sub_self _
    have rem := ih (fun i hi => units i (by omega)) (x-a*d^j)
      (T.sub_mem xt (T.mul_mem aT (T.pow_mem dt _))) small
    simpa using S.add_mem rem (S.mul_mem aS (S.pow_mem ds j))

include K in
theorem diff_prime (p : ℕ) [Fact p.Prime] [CharP K p] [Nontrivial A] (u x : A) :
    diff u p x = x*u^p-u^p*x := by
  let L := LinearMap.mulLeft K u
  let R := LinearMap.mulRight K u
  letI : CharP (Module.End K A) p :=
    charP_of_injective_algebraMap (algebraMap K (Module.End K A)).injective p
  have rel : Commute R L := by
    apply LinearMap.ext
    intro y
    exact mul_assoc _ _ _
  have repr (n : ℕ) : diff u n x = ((R-L)^n) x := by
    induction n with
    | zero => simp [diff]
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ← ih]
      rfl
  rw [repr,sub_pow_char_of_commute p rel]
  simp [R,L,LinearMap.pow_mulLeft,LinearMap.pow_mulRight]

/-- Modular replacement for the central-generation ascent in LT 4.3.
A scalar unit pair with central p-th powers generates the polynomial ring
as soon as its joint constants lie in the given subalgebra. -/
theorem prime_pair_generates (p : ℕ) [Fact p.Prime] [CharP K p] [Nontrivial A]
    (S : Subalgebra K A) {u d : A} (br : d*u-u*d=1) (us : u∈S) (ds : d∈S)
    (up : ∀ x : A, Commute x (u^p)) (dp : ∀ x : A, Commute x (d^p))
    (joint : ∀ x : A, Commute x u → Commute x d → x∈S) : S = ⊤ := by
  let T := Subalgebra.centralizer K ({u} : Set A)
  have memT (t : A) : t ∈ T ↔ Commute t u := by
    simp [T,Subalgebra.mem_centralizer_iff,Commute,SemiconjBy,eq_comm]
  have stableD (x : A) (hx : x∈T) : bracket d x ∈ T := by
    apply (memT _).mpr
    have xu := ((memT x).mp hx).eq
    have du : d*u=1+u*d := eq_add_of_sub_eq br
    change (x*d-d*x)*u=u*(x*d-d*x)
    calc (x*d-d*x)*u = x*(d*u)-d*(x*u) := by noncomm_ring
         _ = x*(d*u)-(d*u)*x := by rw [xu,mul_assoc d u x]
         _ = x+x*(u*d)-(x+(u*d)*x) := by rw [du]; noncomm_ring
         _ = u*(x*d-d*x) := by rw [← mul_assoc x u d,xu]; noncomm_ring
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have pred : p-1+1=p := by omega
  have units (j : ℕ) (hj : j ≤ p-1) : (j.factorial : K) ≠ 0 :=
    isUnit_iff_ne_zero.mp ((IsUnit.natCast_factorial_iff_of_charP p).mpr (by omega))
  have tc (x : A) (hx : x∈T) : x∈S := by
    apply mem_of_nilpotent_bracket S T d (-u) (by change -u*d-d*(-u)=1; noncomm_ring [← br])
      (S.neg_mem us) ((memT _).mpr (Commute.refl u).neg_left) stableD
      (fun y hy eqn => joint y ((memT y).mp hy) (sub_eq_zero.mp eqn))
      (p-1) units x hx
    rw [pred,diff_prime (K := K), (dp x).eq,sub_self]
  apply top_unique
  intro x _
  apply mem_of_nilpotent_bracket S ⊤ u d br ds (by trivial) (fun _ _ => by trivial)
    (fun y _ eqn => tc y ((memT y).mpr (sub_eq_zero.mp eqn))) (p-1) units x (by trivial)
  rw [pred,diff_prime (K := K), (up x).eq,sub_self]

end BirationalBridge

#print axioms BirationalBridge.mem_of_nilpotent_bracket
#print axioms BirationalBridge.diff_prime
#print axioms BirationalBridge.prime_pair_generates
