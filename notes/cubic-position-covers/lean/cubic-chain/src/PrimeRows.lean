import CubicPrincipalCoefficient
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Tactic

namespace BirationalBridge
open CubicPrincipalCoefficient
noncomputable section
variable {D : Type*} [Ring D]

private theorem univariate_independent (p : ℕ) [Fact p.Prime] [CharP D p]
    {u d : D} (br : bracket u d = 1) (c : ℕ → D) (com : ∀ j, Commute (c j) u)
    (n : ℕ) (lt : n<p) (eqn : ∑ j ∈ Finset.range (n+1), c j*d^j = 0) :
    ∀ j ≤ n, c j = 0 := by
  have coeff := principal u d 1 br (by simp [bracket]) c (fun j => sub_eq_zero.mpr (com j).eq) n
  rw [eqn,map_zero,one_pow,nsmul_eq_mul,mul_one] at coeff
  have unit : IsUnit (n.factorial : D) := (IsUnit.natCast_factorial_iff_of_charP p).mpr lt
  have cn : c n = 0 := unit.mul_left_injective (by simpa using coeff.symm)
  cases n with
  | zero => intro j hj; have := Nat.eq_zero_of_le_zero hj; simpa [this] using cn
  | succ n =>
    rw [Finset.sum_range_succ,cn,zero_mul,add_zero] at eqn
    have old := univariate_independent p br c com n (by omega) eqn
    intro j hj
    rcases lt_or_eq_of_le hj with h|rfl
    · exact old j (by omega)
    · exact cn
termination_by n

def rowValue (p : ℕ) (u d : D) (c : ℕ → ℕ → D) : D :=
  ∑ j ∈ Finset.range p, (∑ i ∈ Finset.range p, c j i*u^i)*d^j

theorem rectangle_independent (p : ℕ) [Fact p.Prime] [CharP D p]
    (u d : D) (br : d*u-u*d=1) (c : ℕ → ℕ → D)
    (cu : ∀ j i, Commute (c j i) u) (cd : ∀ j i, Commute (c j i) d)
    (eqn : rowValue p u d c = 0) : ∀ j<p, ∀ i<p, c j i=0 := by
  have hp := (Fact.out : p.Prime).pos
  have pred : p-1+1=p := by omega
  let a := fun j => ∑ i ∈ Finset.range p, c j i*u^i
  have au (j : ℕ) : Commute (a j) u := by
    apply Commute.sum_left
    intro i _
    exact (cu j i).mul_left ((Commute.refl u).pow_left i)
  have zero := univariate_independent p (u := u) (d := d) br a au (p-1) (by omega)
    (by rw [pred]; exact eqn)
  intro j hj i hi
  apply univariate_independent p (u := -d) (d := u) (by change u*(-d)-(-d)*u=1; noncomm_ring [← br])
    (c j) (fun i => (cd j i).neg_right) (p-1) (by omega) (by rw [pred]; exact zero j (by omega)) i (by omega)

/-- A central fraction represented by finite p-PBW rows is a quotient of
two coefficients in the original centre, with a nonzero denominator. -/
theorem centre_witness_of_rows {C : Type*} [CommRing C] (p : ℕ) [Fact p.Prime] [CharP D p]
    (u d : D) (br : d*u-u*d=1) (cmap : C →+* D)
    (cu : ∀ c, Commute (cmap c) u) (cd : ∀ c, Commute (cmap c) d)
    (z : D) (zu : Commute z u) (zd : Commute z d)
    (a b : ℕ → ℕ → C)
    (bn : rowValue p u d (fun j i => cmap (b j i)) ≠ 0)
    (eqn : z*rowValue p u d (fun j i => cmap (b j i)) = rowValue p u d (fun j i => cmap (a j i))) :
    ∃ t s : C, cmap s ≠ 0 ∧ z*cmap s = cmap t := by
  classical
  let c := fun j i => z*cmap (b j i)-cmap (a j i)
  have zero : rowValue p u d c = 0 := by
    apply Eq.trans _ (sub_eq_zero.mpr eqn)
    simp only [rowValue,c,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc,Finset.sum_mul]
  have vals := rectangle_independent p u d br c
    (fun j i => (zu.mul_left (cu _)).sub_left (cu _))
    (fun j i => (zd.mul_left (cd _)).sub_left (cd _)) zero
  by_contra! neg
  apply bn
  apply Finset.sum_eq_zero
  intro j hj
  apply mul_eq_zero_of_left
  apply Finset.sum_eq_zero
  intro i hi
  have ve := sub_eq_zero.mp (vals j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi))
  by_cases nz : cmap (b j i)=0
  · simp [nz]
  · exact (neg (a j i) (b j i) nz ve).elim

end
end BirationalBridge

#print axioms BirationalBridge.centre_witness_of_rows
#print axioms BirationalBridge.rectangle_independent
