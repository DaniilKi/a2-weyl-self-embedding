import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace CubicDescentAssembly.PhysicalDouble
variable {R S : Type*} [Ring R] [Ring S]

/-- The ordinary polynomial numerator of a power of a source momentum
whose one-step denominator is a power of the position. -/
def clearedPower (s H a : R) (step : ℕ) : ℕ → R
  | 0 => 1
  | j+1 => (s*H-(j*step) • a)*clearedPower s H a step j

theorem commute_cleared_power (s H a : R) (rel : H*s=s*H+a) (central : Commute a s) (n : ℕ) :
    (s*H-n • a)*s^n=s^(n+1)*H := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (s*H-(n+1) • a)*s^(n+1)=((s*H-n • a)*s^n)*s-a*s^(n+1) := by
        rw [succ_nsmul,pow_succ]; noncomm_ring
      _ = (s^(n+1)*(H*s))-a*s^(n+1) := by rw [ih,mul_assoc]
      _ = s^((n+1)+1)*H := by rw [rel,mul_add,←(central.pow_right (n+1)).eq,pow_succ s (n+1)]; noncomm_ring

theorem clear_momentum_power (s H a L : R) (h : ℕ) (rel : H*s=s*H+a)
    (central : Commute a s) (den : s^h*L=H) (j : ℕ) :
    s^(j*(h+1))*L^j=clearedPower s H a (h+1) j := by
  induction j with
  | zero => simp [clearedPower]
  | succ j ih =>
    let n := j*(h+1)
    have ex : (j+1)*(h+1)=(n+1)+h := by dsimp [n]; ring
    calc
      _ = (s^(n+1)*(s^h*L))*L^j := by rw [ex,pow_add,pow_succ' L]; simp only [mul_assoc]
      _ = ((s*H-n • a)*s^n)*L^j := by rw [den,commute_cleared_power s H a rel central n]
      _ = (s*H-n • a)*clearedPower s H a (h+1) j := by rw [mul_assoc]; exact congrArg _ ih

def clearedRow (s H a : R) (step m : ℕ) (c : ℕ → R) : R :=
  ∑ j ∈ Finset.range (m+1), s^(m*step-j*step)*c j*clearedPower s H a step j

theorem clear_operator_row (s H a L : R) (h m : ℕ) (c : ℕ → R) (rel : H*s=s*H+a)
    (central : Commute a s) (coeff : ∀ j, Commute (c j) s) (den : s^h*L=H) :
    s^(m*(h+1))*(∑ j ∈ Finset.range (m+1), c j*L^j)=clearedRow s H a (h+1) m c := by
  rw [Finset.mul_sum,clearedRow]
  apply Finset.sum_congr rfl
  intro j hj
  let m' := m*(h+1)
  let j' := j*(h+1)
  have le : j'≤m' := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [←clear_momentum_power s H a L h rel central den j]
  change s^m'*(c j*L^j)=s^(m'-j')*c j*(s^j'*L^j)
  calc
    _ = (s^(m'-j')*s^j')*(c j*L^j) := by rw [←pow_add,Nat.sub_add_cancel le]
    _ = _ := by
      rw [mul_assoc (s^(m'-j')) (s^j'),←mul_assoc (s^j') (c j),←((coeff j).pow_right j').eq]
      simp only [mul_assoc]

theorem map_cleared_power (f : R →+* S) (s H a : R) (step j : ℕ) :
    f (clearedPower s H a step j)=clearedPower (f s) (f H) (f a) step j := by
  induction j with
  | zero => simp [clearedPower]
  | succ j ih => simp [clearedPower,ih]

theorem map_cleared_row (f : R →+* S) (s H a : R) (step m : ℕ) (c : ℕ → R) :
    f (clearedRow s H a step m c)=clearedRow (f s) (f H) (f a) step m (fun j => f (c j)) := by
  simp only [clearedRow,map_sum,map_mul,map_pow,map_cleared_power]

#print axioms CubicDescentAssembly.PhysicalDouble.commute_cleared_power
#print axioms CubicDescentAssembly.PhysicalDouble.clear_momentum_power
#print axioms CubicDescentAssembly.PhysicalDouble.clear_operator_row
#print axioms CubicDescentAssembly.PhysicalDouble.map_cleared_row
end CubicDescentAssembly.PhysicalDouble
