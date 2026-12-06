import CubicRotationTrace
import MonomialRows

namespace CubicRotationTrace
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- Diagonal of (zˡ Dʲ)(zⁱ Dᵏ), as a polynomial in the input degree. -/
def monomialDiagonal (K : Type*) [Field K] (l j i k : ℕ) : K[X] :=
  if l+i=j+k then descPochhammer K k * taylor ((i : K)-k) (descPochhammer K j) else 0

theorem monomialDiagonal_action (l j i k n : ℕ) (hn : j+k ≤ n) :
    PowerSeries.coeff n
      (PowerSeries.monomial l (1 : K) * (PowerSeries.derivative (R := K))^[j]
        (PowerSeries.monomial i 1 * (PowerSeries.derivative (R := K))^[k]
          (PowerSeries.monomial n 1))) = (monomialDiagonal K l j i k).eval (n : K) := by
  rw [FormalOperatorRows.composition_on_monomial, PowerSeries.coeff_monomial]
  have hk : k ≤ n := by omega
  have castEq : (n : K)+((i : K)-k) = ((i+(n-k) : ℕ) : K) := by
    rw [Nat.cast_add,Nat.cast_sub hk]; ring
  by_cases h : l+i=j+k
  · have eqn : n = l+(i+(n-k)-j) := by omega
    simp [monomialDiagonal,h,eqn.symm,taylor_apply,eval_comp,castEq,
      descPochhammer_eval_eq_descFactorial,mul_comm]
    left
    rw [← Nat.cast_add,descPochhammer_eval_eq_descFactorial]
  · have ne : n ≠ l+(i+(n-k)-j) := by omega
    simp [monomialDiagonal,h,ne]

private theorem swap_upward (w : K) (hw : w ≠ 1) (hw0 : w ≠ 0)
    (l j i k : ℕ) (balance : l+i=j+k) (up : k ≤ i) (period : w^i=w^k) :
    traceDiagonal w hw (monomialDiagonal K l j i k) =
      traceDiagonal w hw (monomialDiagonal K i k l j) := by
  let s := i-k
  have his : i=k+s := by dsimp [s]; omega
  have hjs : j=l+s := by omega
  have hp : w^s=1 := by
    rw [his,pow_add] at period
    exact mul_left_cancel₀ (pow_ne_zero _ hw0) (period.trans (mul_one _).symm)
  have hs : s ≤ j := by omega
  have ci : (i : K)-k = s := by rw [his,Nat.cast_add]; ring
  have cl : (l : K)-j = -(s : K) := by rw [hjs,Nat.cast_add]; ring
  simpa [monomialDiagonal,balance,show i+l=k+j by omega,ci,cl] using
    opposite_diagonals w hw s j k hp hs

/-- Cyclicity on each pair of rotation-invariant differential monomials,
including the case of unequal total shifts (both diagonals vanish). -/
theorem monomial_trace_cyclic (w : K) (hw : w ≠ 1) (hw0 : w ≠ 0)
    (l j i k : ℕ) (ha : w^l=w^j) (hb : w^i=w^k) :
    traceDiagonal w hw (monomialDiagonal K l j i k) =
      traceDiagonal w hw (monomialDiagonal K i k l j) := by
  by_cases h : l+i=j+k
  · by_cases up : k ≤ i
    · exact swap_upward w hw hw0 l j i k h up hb
    · exact (swap_upward w hw hw0 i k l j (by omega) (by omega) ha).symm
  · simp [monomialDiagonal,h,show i+l ≠ k+j by omega]

end
end CubicRotationTrace
