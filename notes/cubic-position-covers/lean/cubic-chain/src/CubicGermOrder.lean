import CubicPrincipalCoefficient
import Mathlib.Algebra.CharP.Defs

namespace CubicPrincipalCoefficient
variable {D : Type*} [DivisionRing D] [CharZero D]

private theorem above_order (u V c : D) (unit : bracket u V=c) (fixed : Commute c u)
    (a : ℕ → D) (coeff : ∀ i, Commute (a i) u) (j n : ℕ) (lt : j<n) :
    diff u n (∑ i ∈ Finset.range (j+1), a i*V^i) = 0 := by
  induction n, lt using Nat.le_induction with
  | base =>
    change bracket u (diff u j _) = 0
    rw [principal u V c unit (sub_eq_zero.mpr fixed.eq) a (fun i => sub_eq_zero.mpr (coeff i).eq)]
    rw [nsmul_eq_mul]
    exact sub_eq_zero.mpr ((coeff j).mul_left ((Nat.commute_cast u j.factorial).symm.mul_left (fixed.pow_left j))).eq
  | succ n _ ih => change bracket u _ = 0; rw [ih,map_zero]

private theorem order_le (u V W c d : D) (v : bracket u V=c) (w : bracket u W=d)
    (hc : Commute c u) (hd : Commute d u) (nz : c ≠ 0)
    (a b : ℕ → D) (ac : ∀ i, Commute (a i) u) (bc : ∀ i, Commute (b i) u)
    (j k : ℕ) (top : a j ≠ 0)
    (eqn : ∑ i ∈ Finset.range (j+1), a i*V^i = ∑ i ∈ Finset.range (k+1), b i*W^i) : j ≤ k := by
  by_contra! lt
  have compare := congrArg (diff u j) eqn
  rw [principal u V c v (sub_eq_zero.mpr hc.eq) a (fun i => sub_eq_zero.mpr (ac i).eq),
    above_order u W d w hd b bc k j lt,nsmul_eq_mul] at compare
  have fact : (j.factorial : D) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  exact mul_ne_zero top (mul_ne_zero fact (pow_ne_zero j nz)) compare

/-- A finite change of momentum preserves differential order. Repeated
commutators with the target coordinate give its leading coefficient. -/
theorem compare_orders (u V W c : D) (v : bracket u V=c) (w : bracket u W=1)
    (hc : Commute c u) (nz : c ≠ 0)
    (a b : ℕ → D) (ac : ∀ i, Commute (a i) u) (bc : ∀ i, Commute (b i) u)
    (j k : ℕ) (atop : a j ≠ 0) (btop : b k ≠ 0)
    (eqn : ∑ i ∈ Finset.range (j+1), a i*V^i = ∑ i ∈ Finset.range (k+1), b i*W^i) :
    j=k ∧ a j*c^j=b k := by
  have h := le_antisymm (order_le u V W c 1 v w hc (Commute.one_left _) nz a b ac bc j k atop eqn)
    (order_le u W V 1 c w v (Commute.one_left _) hc one_ne_zero b a bc ac k j btop eqn.symm)
  subst k
  refine ⟨rfl,?_⟩
  have test := congrArg (diff u j) eqn
  rw [principal u V c v (sub_eq_zero.mpr hc.eq) a (fun i => sub_eq_zero.mpr (ac i).eq),
      principal u W 1 w (sub_eq_zero.mpr (Commute.one_left u).eq) b (fun i => sub_eq_zero.mpr (bc i).eq),
      one_pow,nsmul_eq_mul,nsmul_eq_mul,mul_one,← (Nat.commute_cast (c^j) j.factorial).eq,← mul_assoc] at test
  exact mul_right_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero j : (j.factorial : D) ≠ 0) test

end CubicPrincipalCoefficient

