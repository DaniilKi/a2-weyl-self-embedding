import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace CubicDescentAssembly
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def translate (a : K) (F : K[X]) := F.comp (X+C a)

private def primitive (B : K[X]) : ℕ → K[X]
  | 0 => 0
  | n+1 => primitive B n - translate (n : K) B

omit [CharZero K] in
private theorem twice_translate (a b : K) (F : K[X]) :
    translate b (translate a F)=translate (a+b) F := by
  simp only [translate,comp_assoc,add_comp,X_comp,C_comp,map_add]
  congr 1
  ring

private theorem one_difference (B : K[X]) (m : ℕ) :
    translate 1 (primitive B m)-primitive B m = B-translate (m : K) B := by
  induction m with
  | zero => simp [primitive,translate]
  | succ n ih =>
    change (primitive B n-translate (n : K) B).comp (X+C 1) - _ = _
    rw [sub_comp]
    change translate 1 (primitive B n)-translate 1 (translate (n : K) B)-
      (primitive B n-translate (n : K) B)=_
    rw [twice_translate,Nat.cast_succ]
    linear_combination ih

/-- Every antidifference of one is linear. The quadratic divisor below also
works when the two marked roots coincide. -/
theorem quadratic_antidifference_obstruction (twist : K) (G : K[X])
    (divides : X*(X-C (twist+1)) ∣ G) : G.comp (X+1)-G ≠ 1 := by
  intro eqn
  have atNat (n : ℕ) : G.eval (n : K)=G.eval 0+n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have d := congrArg (eval (n : K)) eqn
      simp only [eval_sub,eval_comp,eval_add,eval_X,eval_one] at d
      rw [Nat.cast_succ]
      linear_combination d+ih
  have eqG : G=X+C (G.eval 0) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
    rintro _ ⟨n,rfl⟩
    simpa [add_comm] using atNat n
  rw [eqG] at divides
  have bound := natDegree_le_of_dvd divides (X_add_C_ne_zero (G.eval 0))
  rw [natDegree_mul X_ne_zero (X_sub_C_ne_zero _),natDegree_X,natDegree_X_sub_C,
    natDegree_X_add_C] at bound
  omega

omit [CharZero K] in
private theorem primitive_divisible (twist : K) (m : ℕ) (f g : K[X])
    (negative : ∀ i<m, g.eval (i : K)=0)
    (positive : ∀ i<m, f.eval (twist-(i : K))=0) :
    let B := translate (-(m : K)) f*g
    X*(X-C (twist+1)) ∣ primitive B m := by
  intro B
  have each (i : ℕ) (hi : i < m) : X*(X-C (twist+1)) ∣ translate (i : K) B := by
    have first : X ∣ translate (i : K) g := by
      simpa only [map_zero,sub_zero] using
        (dvd_iff_isRoot.mpr (show (translate (i : K) g).IsRoot 0 by simp [translate,IsRoot,eval_comp,negative i hi]))
    have ht : m-1-i < m := by omega
    have ei : (twist+1)+(i : K)-(m : K)=twist-((m-1-i : ℕ) : K) := by
      rw [Nat.cast_sub (show i≤m-1 by omega),Nat.cast_sub (show 1≤m by omega),Nat.cast_one]
      ring
    have second : X-C (twist+1) ∣ translate (i : K) (translate (-(m : K)) f) := by
      apply dvd_iff_isRoot.mpr
      simpa [translate,IsRoot,eval_comp,← sub_eq_add_neg,ei] using positive _ ht
    change X*(X-C (twist+1)) ∣ (translate (-(m : K)) f*g).comp (X+C (i : K))
    rw [mul_comp,mul_comm X (X-C (twist+1))]
    exact mul_dvd_mul second first
  have partialDvd (n : ℕ) (bound : n ≤ m) : X*(X-C (twist+1)) ∣ primitive B n := by
    induction n with
    | zero => exact dvd_zero _
    | succ n ih => exact dvd_sub (ih (by omega)) (each n (by omega))
  exact partialDvd m le_rfl

/-- The zero-shift parts of finitely many commutators of opposite regular
shifts cannot sum to one in the two twisted projective charts. The signs can
be absorbed into the polynomial f. -/
theorem opposite_shift_sum_ne_one {ι : Type*} (T : Finset ι) (m : ι → ℕ)
    (f g : ι → K[X]) (twist : K)
    (negative : ∀ k ∈ T, ∀ i<m k, (g k).eval (i : K)=0)
    (positive : ∀ k ∈ T, ∀ i<m k, (f k).eval (twist-(i : K))=0) :
    let B : ι → K[X] := fun k => (f k).comp (X+C (-(m k : K)))*g k;
    T.sum (fun k : ι => B k-(B k).comp (X+C (m k : K))) ≠ 1 := by
  intro B eqn
  let G := ∑ k ∈ T, primitive (B k) (m k)
  have dv : X*(X-C (twist+1)) ∣ G := Finset.dvd_sum fun k hk =>
    primitive_divisible twist (m k) (f k) (g k) (negative k hk) (positive k hk)
  apply quadratic_antidifference_obstruction twist G dv
  change (∑ k ∈ T, primitive (B k) (m k)).comp _ - _=1
  rw [sum_comp]
  change (∑ k ∈ T, (primitive (B k) (m k)).comp (X+1)) -
    (∑ k ∈ T, primitive (B k) (m k))=1
  rw [← Finset.sum_sub_distrib]
  apply Eq.trans _ eqn
  apply Finset.sum_congr rfl
  intro k _
  simpa only [translate,map_one] using one_difference (B k) (m k)

#print axioms quadratic_antidifference_obstruction
#print axioms opposite_shift_sum_ne_one
end
end CubicDescentAssembly
