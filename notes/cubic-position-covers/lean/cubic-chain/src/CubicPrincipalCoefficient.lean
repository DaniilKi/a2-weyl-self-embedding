import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NoncommRing

namespace CubicPrincipalCoefficient

variable {R : Type*} [Ring R]

/-- Commutation with a position coordinate, with [D,u]=1 in the usual chart. -/
def bracket (u : R) : R →+ R where
  toFun t := t*u-u*t
  map_zero' := by simp
  map_add' a b := by noncomm_ring

def diff (u : R) : ℕ → R →+ R
  | 0 => AddMonoidHom.id R
  | n+1 => (bracket u).comp (diff u n)

private theorem product (u a b : R) :
    bracket u (a*b) = bracket u a*b+a*bracket u b := by
  change _*u-u*_ = (_*u-u*_)*_ + _*(_*u-u*_)
  noncomm_ring

private theorem constant_left (u a : R) (ha : bracket u a = 0) (n : ℕ) (t : R) :
    diff u n (a*t) = a * diff u n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change bracket u (diff u n (a*t)) = a*bracket u (diff u n t)
    rw [ih,product,ha,zero_mul,zero_add]

private theorem linear_factor (u D c : R) (hD : bracket u D = c) (hc : bracket u c = 0)
    (n : ℕ) (T : R) : diff u (n+1) (T*D) =
      diff u (n+1) T*D + (n+1) • (diff u n T*c) := by
  induction n with
  | zero => simpa [diff,hD] using product u T D
  | succ n ih =>
    change bracket u (diff u (n+1) (T*D)) = _
    rw [ih,map_add,map_nsmul,product,product,hD,hc,mul_zero,add_zero]
    let X := bracket u (diff u (n+1) T)*D
    let Y := diff u (n+1) T*c
    change (X+Y)+(n+1) • Y = X+(n+1+1) • Y
    rw [show (n+1+1) • Y = (n+1) • Y + Y from succ_nsmul Y (n+1)]; abel

private theorem after_zero (u T : R) {n : ℕ} (atN : diff u n T = 0) :
    ∀ k ≥ n, diff u k T = 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact atN
  | succ k _ ih => change bracket u (diff u k T) = 0; rw [ih,map_zero]

theorem power_diagonal (u D c : R) (hD : bracket u D = c) (hc : bracket u c = 0)
    (n : ℕ) : diff u n (D^n) = n.factorial • c^n ∧ diff u (n+1) (D^n) = 0 := by
  induction n with
  | zero => simp [diff,bracket]
  | succ n ih =>
    constructor
    · rw [pow_succ D,linear_factor u D c hD hc,ih.2,zero_mul,zero_add,ih.1,
        Nat.factorial_succ,pow_succ c]
      simp only [nsmul_eq_mul,Nat.cast_mul,mul_assoc]
    · rw [pow_succ D,linear_factor u D c hD hc,
        after_zero u (D^n) ih.2 (n+1+1) (by omega),ih.2]
      simp

/-- Taking j commutators extracts the principal coefficient of an order-j
operator, even when D does not commute with its first commutator c. -/
theorem principal (u D c : R) (hD : bracket u D = c) (hc : bracket u c = 0)
    (a : ℕ → R) (ha : ∀ i, bracket u (a i)=0) (j : ℕ) :
    diff u j (∑ i ∈ Finset.range (j+1), a i * D^i) = a j * (j.factorial • c^j) := by
  rw [map_sum,Finset.sum_eq_single j]
  · rw [constant_left u _ (ha j), (power_diagonal u D c hD hc j).1]
  · intro i hi hij
    have lt : i < j := by have := Finset.mem_range.mp hi; omega
    rw [constant_left u _ (ha i),after_zero u (D^i) (power_diagonal u D c hD hc i).2 j lt,mul_zero]
  · simp

end CubicPrincipalCoefficient
