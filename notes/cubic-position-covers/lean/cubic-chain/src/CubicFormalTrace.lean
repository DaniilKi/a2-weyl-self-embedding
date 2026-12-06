import CubicMonomialTrace
import Mathlib.Algebra.Polynomial.Roots

namespace CubicRotationTrace
open PowerSeries
noncomputable section
variable {K : Type*} [Field K]

/-- Only coefficients whose two exponents sum to j+k can appear on the
diagonal of the product. In particular the sum is finite for formal series. -/
def pairDiagonal (a : PowerSeries K) (j : ℕ) (b : PowerSeries K) (k : ℕ) : Polynomial K :=
  ∑ li ∈ Finset.antidiagonal (j+k),
    (coeff li.1 a * coeff li.2 b) • monomialDiagonal K li.1 j li.2 k

theorem pairDiagonal_action (a : PowerSeries K) (j : ℕ) (b : PowerSeries K) (k n : ℕ)
    (hn : j+k ≤ n) :
    coeff n (a * (derivative (R := K))^[j]
      (b * (derivative (R := K))^[k] (monomial n 1))) = (pairDiagonal a j b k).eval (n : K) := by
  have hder := FormalOperatorRows.term_on_monomial 0 k n (1 : K) 1
  have h0 : monomial 0 (1 : K) = 1 := by simp [monomial_eq_C_mul_X_pow]
  rw [h0,one_mul,zero_add,one_mul,mul_one] at hder
  rw [hder, monomial_eq_C_mul_X_pow, ← mul_assoc, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [pairDiagonal, Polynomial.eval_finsetSum, Polynomial.eval_smul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_eq_mul,
    coeff_iterate_derivative,coeff_mul_X_pow', coeff_mul_C]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.succ_le_succ hn))
  · intro l hl
    have hl' := Finset.mem_sdiff.mp hl
    have hln := Finset.mem_range.mp hl'.1
    have hlbig : j+k < l := by have := hl'.2; simp at this; omega
    simp [show ¬ n-k ≤ n-l+j by omega]
  · intro l hl
    have hl' := Finset.mem_range.mp hl
    have h1 : l+(j+k-l) = j+k := by omega
    have h2 : n-k ≤ n-l+j := by omega
    have h3 : n-l+j-(n-k)=j+k-l := by omega
    have h4 : (n : K) + (((j+k-l : ℕ) : K) - k) = ((n-l+j : ℕ) : K) := by
      rw [Nat.cast_sub (by omega : l ≤ j+k), Nat.cast_add, Nat.cast_add,
        Nat.cast_sub (by omega : l ≤ n)]
      ring
    simp only [monomialDiagonal,h1,ite_true,Polynomial.eval_mul,Polynomial.taylor_apply,
      Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,h4,
      descPochhammer_eval_eq_descFactorial,h2,h3]
    rw [Nat.add_descFactorial_eq_ascFactorial]
    ring

/-- Regular normal coefficients fixed by z ↦ wz can have a nonzero
coefficient of z^i in the order-j term only if w^i=w^j. -/
def rotationSupport (w : K) (a : PowerSeries K) (j : ℕ) : Prop :=
  ∀ i, coeff i a ≠ 0 → w^i = w^j

theorem pair_trace_cyclic (w : K) (hw : w ≠ 1) (hw0 : w ≠ 0)
    (a : PowerSeries K) (j : ℕ) (b : PowerSeries K) (k : ℕ)
    (ha : rotationSupport w a j) (hb : rotationSupport w b k) :
    traceDiagonal w hw (pairDiagonal a j b k) = traceDiagonal w hw (pairDiagonal b k a j) := by
  simp only [pairDiagonal,map_sum,map_smul]
  rw [add_comm k j, ← Finset.Nat.sum_antidiagonal_swap]
  apply Finset.sum_congr rfl
  rintro ⟨l,i⟩ _
  by_cases hal : coeff i a = 0
  · simp [hal]
  by_cases hbi : coeff l b = 0
  · simp [hbi]
  simp [monomial_trace_cyclic w hw hw0 i j l k (ha i hal) (hb l hbi),mul_comm]

def compositionDiagonal {m k : ℕ} (a : Fin (m+1) → PowerSeries K)
    (b : Fin (k+1) → PowerSeries K) : Polynomial K := ∑ j, ∑ i, pairDiagonal (a j) j (b i) i

theorem compositionDiagonal_action {m k : ℕ} (a : Fin (m+1) → PowerSeries K)
    (b : Fin (k+1) → PowerSeries K) (n : ℕ) (hn : m+k ≤ n) :
    coeff n (FormalOperatorRows.act a (FormalOperatorRows.act b (monomial n 1))) =
      (compositionDiagonal a b).eval (n : K) := by
  have iter_sum (j : ℕ) (F : Fin (k+1) → PowerSeries K) :
      derivative^[j] (∑ i, F i) = ∑ i, derivative^[j] (F i) := by
    induction j with
    | zero => simp
    | succ j ih => simp only [Function.iterate_succ_apply',ih,map_sum]
  simp only [compositionDiagonal,Polynomial.eval_finsetSum, FormalOperatorRows.act, iter_sum,
    Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact pairDiagonal_action _ _ _ _ _ (by have := j.isLt; have := i.isLt; omega)

/-- At a nontrivial rotation, two invariant finite-order regular formal
differential operators cannot have unit commutator. -/
theorem no_unit_bracket [CharZero K] (w : K) (hw : w ≠ 1) (hw0 : w ≠ 0)
    {m k : ℕ} (a : Fin (m+1) → PowerSeries K) (b : Fin (k+1) → PowerSeries K)
    (ha : ∀ j, rotationSupport w (a j) j) (hb : ∀ i, rotationSupport w (b i) i) :
    ¬ ∀ f, FormalOperatorRows.act a (FormalOperatorRows.act b f) -
           FormalOperatorRows.act b (FormalOperatorRows.act a f) = f := by
  intro h
  let p := compositionDiagonal a b - compositionDiagonal b a - 1
  have inj : Function.Injective (fun n : ℕ => ((n+m+k : ℕ) : K)) := by
    intro n n' he
    have he' := Nat.cast_injective (R := K) he
    omega
  have zero : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    let N := n+m+k
    have he := congrArg (coeff N) (h (monomial N 1))
    rw [map_sub,compositionDiagonal_action _ _ _ (by dsimp [N]; omega),
      compositionDiagonal_action _ _ _ (by dsimp [N]; omega),coeff_monomial] at he
    change p.eval (N : K) = 0
    simpa [p,Polynomial.eval_sub,sub_eq_zero] using he
  have cyclic : traceDiagonal w hw (compositionDiagonal a b) =
      traceDiagonal w hw (compositionDiagonal b a) := by
    simp only [compositionDiagonal,map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      pair_trace_cyclic w hw hw0 _ _ _ _ (ha j) (hb i)
  apply trace_one_ne_zero w hw
  have tz := congrArg (traceDiagonal w hw) zero
  simpa [p,map_sub,cyclic] using tz

end
end CubicRotationTrace
