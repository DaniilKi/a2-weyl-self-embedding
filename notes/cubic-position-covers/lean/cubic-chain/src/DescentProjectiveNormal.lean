import DescentProjectiveShiftAudit
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Derivative

namespace CubicDescentAssembly.ProjectiveShift
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- A finite list of actual normal monomials c z^u ∂^v in a chart. -/
structure NormalOperator (K : Type*) where
  terms : List (ℕ × ℕ × K)

def normalRows (A : NormalOperator K) (k : ℤ) : K[X] :=
  (A.terms.map fun t =>
    if (t.1 : ℤ) - (t.2.1 : ℤ) = k then C t.2.2 * descPochhammer K t.2.1 else 0).sum

theorem normal_monomial_action (u v i : ℕ) (c : K) :
    C c * X^u * (derivative^[v] (X^i : K[X])) =
    monomial (u + (i-v)) (c * (descPochhammer K v).eval (i : K)) := by
  rw [iterate_derivative_X_pow_eq_C_mul, descPochhammer_eval_eq_descFactorial,
    ← C_mul_X_pow_eq_monomial, map_mul, pow_add]
  ring

private theorem normal_rows_roots_list (ts : List (ℕ × ℕ × K)) (m i : ℕ) (hi : i < m) :
    (normalRows ⟨ts⟩ (-(m : ℤ))).eval (i : K) = 0 := by
  induction ts with
  | nil => simp [normalRows]
  | cons t ts ih =>
    rcases t with ⟨u,v,c⟩
    by_cases e : (u : ℤ) - (v : ℤ) = -(m : ℤ)
    · have hv : i < v := by omega
      simpa [normalRows,e,descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_zero_iff_lt.mpr hv] using ih
    · simpa [normalRows,e] using ih

/-- Two normal forms represent the same twisted projective operator when
the reciprocal row is obtained by k ↦ −k, E ↦ λ−E. Only this coordinate
identity is needed in addition to their finite ordinary differential form. -/
def MatchedCharts (A R : NormalOperator K) (twist : K) : Prop :=
  ∀ k : ℤ, normalRows R (-k) = (normalRows A k).comp (C twist-X)

theorem normal_chart_roots {A R : NormalOperator K} {twist : K}
    (glue : MatchedCharts A R twist) (m i : ℕ) (hi : i < m) :
    (normalRows A (-(m : ℤ))).eval (i : K) = 0 ∧
    (normalRows A (m : ℤ)).eval (twist-(i : K)) = 0 := by
  refine ⟨normal_rows_roots_list A.terms m i hi, ?_⟩
  have h := normal_rows_roots_list R.terms m i hi
  rw [glue] at h
  simpa [eval_comp] using h

theorem matched_normal_commutator_diagonal_ne_one [CharZero K]
    {ι : Type*} (T : Finset ι) (m : ι → ℕ)
    (a ar b br : ι → NormalOperator K) (c : ι → K) (twist : K)
    (ha : ∀ k ∈ T, MatchedCharts (a k) (ar k) twist)
    (hb : ∀ k ∈ T, MatchedCharts (b k) (br k) twist) :
    let B : ι → K[X] := fun k =>
      ((C (c k)*normalRows (a k) (m k : ℤ)).comp (X+C (-(m k : K)))) *
      normalRows (b k) (-(m k : ℤ));
    T.sum (fun k => B k-(B k).comp (X+C (m k : K))) ≠ 1 := by
  apply opposite_shift_sum_ne_one T m _ _ twist
  · intro k hk i hi
    exact (normal_chart_roots (hb k hk) (m k) i hi).1
  · intro k hk i hi
    simp [eval_mul,(normal_chart_roots (ha k hk) (m k) i hi).2]
end
end CubicDescentAssembly.ProjectiveShift
#print axioms CubicDescentAssembly.ProjectiveShift.normal_monomial_action
#print axioms CubicDescentAssembly.ProjectiveShift.normal_chart_roots
#print axioms CubicDescentAssembly.ProjectiveShift.matched_normal_commutator_diagonal_ne_one

