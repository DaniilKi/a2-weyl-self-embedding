import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Tactic.ComputeDegree
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! The degree and triple pole of the rational function in §4. The parameter
p may be any nonzero member of a characteristic-zero coefficient field. -/
namespace RankTwo.QuarticSymbol
open Polynomial Module
open scoped Classical
variable {K : Type*} [Field K] [CharZero K]

noncomputable def numerator (p : K) : K[X] :=
  -(X^4) + C (6*p) * X^2 + C (3*p^2)

noncomputable def value (p : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (numerator p) /
    algebraMap K[X] (RatFunc K) (C (8 : K) * X)

theorem degree_and_pole (p : K) (hp : p ≠ 0) :
    finrank (IntermediateField.adjoin K {value p}) (RatFunc K) = 4 ∧
      (value p).intDegree = 3 := by
  classical
  let N := numerator p
  let Q : K[X] := C (8 : K) * X
  let w := value p
  have hn : N.natDegree = 4 := by unfold N numerator; compute_degree!
  have hq : Q.natDegree = 1 := by unfold Q; compute_degree!
  have n0 : N ≠ 0 := fun e => by simp [e] at hn
  have q0 : Q ≠ 0 := fun e => by simp [e] at hq
  have hw : w ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero n0) (RatFunc.algebraMap_ne_zero q0)
  have hcross : w.num * Q = N * w.denom := (RatFunc.num_mul_eq_mul_denom_iff q0).2 rfl
  have hz := congrArg (Polynomial.eval 0) hcross
  have hc : w.denom.eval 0 = 0 := by
    simpa [N,Q,numerator,hp] using hz.symm
  have hdiv : X ∣ w.denom := Polynomial.X_dvd_iff.mpr (w.denom.coeff_zero_eq_eval_zero.trans hc)
  have lo := Polynomial.natDegree_le_of_dvd hdiv w.denom_ne_zero
  have hi := Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd N Q) q0
  change w.denom.natDegree ≤ Q.natDegree at hi
  rw [Polynomial.natDegree_X] at lo
  have hd : w.denom.natDegree = 1 := by omega
  have hdg := congrArg Polynomial.natDegree hcross
  rw [Polynomial.natDegree_mul (RatFunc.num_ne_zero hw) q0,
    Polynomial.natDegree_mul n0 w.denom_ne_zero,hn,hq,hd] at hdg
  have hnum : w.num.natDegree = 4 := by omega
  change finrank (IntermediateField.adjoin K {w}) (RatFunc K) = 4 ∧ w.intDegree = 3
  simp [RatFunc.finrank_eq_max_natDegree, RatFunc.intDegree,hd,hnum]

#print axioms degree_and_pole

open WithZero

private theorem three_powers {B L : Type*} [Field B] [Field L] [Algebra B L]
    (v : Valuation L ℤᵐ⁰) (base : ∀ a : B, a ≠ 0 →
      ∃ n : ℤ, v (algebraMap B L a) = exp (3*n))
    (x : L) {t : ℤ} (hx : v x = exp t) (ht : t % 3 ≠ 0) :
    LinearIndependent B (fun i : Fin 3 => x ^ (i : ℕ)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c he j
  by_contra hj
  let f (i : Fin 3) : L := c i • x ^ (i : ℕ)
  have valTerm (i : Fin 3) (hc : c i ≠ 0) :
      ∃ n : ℤ, v (f i) = exp (3*n + (i : ℕ)*t) := by
    obtain ⟨n, hn⟩ := base _ hc
    refine ⟨n, ?_⟩
    simp only [f, Algebra.smul_def,map_mul,map_pow,hn,hx,exp_add,← exp_nsmul]
    rfl
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun i => v (f i)) Finset.univ_nonempty
  obtain ⟨_,hp⟩ := valTerm j hj
  have hpos : 0 < v (f a) := lt_of_lt_of_le (by rw [hp]; exact exp_pos) (ha j (Finset.mem_univ _))
  have ca : c a ≠ 0 := fun h => by simp [f,h] at hpos
  have hn := v.map_sum_eq_of_lt (s := Finset.univ) (f := f) (j := a) (by simp) (by
    intro i hi
    have hia : i ≠ a := by simpa using hi
    apply lt_of_le_of_ne (ha _ (Finset.mem_univ _))
    intro equiv
    by_cases ci : c i = 0
    · simp [f,ci] at equiv
      exact (ne_of_gt hpos) equiv.symm
    obtain ⟨m,hm⟩ := valTerm i ci
    obtain ⟨n,hn⟩ := valTerm a ca
    have eqn := exp_injective (hm.symm.trans (equiv.trans hn))
    fin_cases i <;> fin_cases a <;> simp_all <;> omega)
  change (∑ i, f i) = 0 at he
  rw [he,map_zero] at hn
  exact (ne_of_gt hpos) hn.symm

private theorem base_values (p : K) (hp : p ≠ 0)
    (a : IntermediateField.adjoin K {value p}) (ha : a ≠ 0) :
    ∃ n : ℤ, RatFunc.inftyValuation K (a : RatFunc K) = exp (3*n) := by
  classical
  let w := value p
  let v := RatFunc.inftyValuation K
  have hdeg := (degree_and_pole p hp).2
  have hw : w ≠ 0 := by intro h; change w.intDegree = 3 at hdeg; simp [h] at hdeg
  have hv : v w = exp (3 : ℤ) := by
    rw [RatFunc.inftyValuation_apply,RatFunc.inftyValuation_of_nonzero _ hw,hdeg]
  have hgt : 1 < v w := by simp [hv]
  obtain ⟨r,s,hrs⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 a.property
  have hr : r ≠ 0 := by intro h; simp [h] at hrs; exact ha hrs
  have hs : s ≠ 0 := by intro h; simp [h] at hrs; exact ha hrs
  use (r.natDegree : ℤ) - s.natDegree
  change v _ = _
  rw [hrs,map_div₀, Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X w hgt hr,
    Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X w hgt hs,
    hv,← exp_nsmul,← exp_nsmul,← exp_sub]
  congr 1
  simp
  <;> ring

/-- The triple pole excludes a quadratic-by-quadratic tower. For a proposed
middle field, test whether all of its pole orders are multiples of three. -/
theorem noIntermediate (p : K) (hp : p ≠ 0)
    (M : IntermediateField (IntermediateField.adjoin K {value p}) (RatFunc K)) :
    M = ⊥ ∨ M = ⊤ := by
  classical
  let B := IntermediateField.adjoin K {value p}
  let E := RatFunc K
  let v := RatFunc.inftyValuation K
  have dim : finrank B E = 4 := (degree_and_pole p hp).1
  let : Module.Finite B E := Module.finite_of_finrank_pos (by omega)
  have tower : finrank B M * finrank M E = 4 := (finrank_mul_finrank B M E).trans dim
  by_contra! h
  have d1 : finrank B M ≠ 1 := fun e => h.1 (IntermediateField.finrank_eq_one_iff.mp e)
  have d2 : finrank M E ≠ 1 := fun e => h.2 (IntermediateField.finrank_eq_one_iff_eq_top.mp e)
  have pair : finrank B M = 2 ∧ finrank M E = 2 := by
    have ha := Nat.le_of_dvd (by decide : 0 < 4) (show finrank B M ∣ 4 from ⟨_,tower.symm⟩)
    have hb := Nat.le_of_dvd (by decide : 0 < 4) (show finrank M E ∣ 4 from ⟨_,(Nat.mul_comm _ _).trans tower |>.symm⟩)
    generalize finrank B M = m at *; generalize finrank M E = n at *
    interval_cases m <;> interval_cases n <;> omega
  by_cases allThree : ∀ z : M, z ≠ 0 → (z : RatFunc K).intDegree % 3 = 0
  · have image (z : M) (hz : z ≠ 0) : ∃ n : ℤ, v (algebraMap M E z) = exp (3*n) := by
      use (z : RatFunc K).intDegree / 3
      change RatFunc.inftyValuation K (z : RatFunc K) = _
      rw [RatFunc.inftyValuation_apply,RatFunc.inftyValuation_of_nonzero _ (by exact_mod_cast hz)]
      congr 1
      have := allThree z hz
      omega
    have ind := three_powers v image RatFunc.X (RatFunc.inftyValuation.X K) (by decide)
    have bound := ind.fintype_card_le_finrank
    change Fintype.card (Fin 3) ≤ finrank M E at bound
    simp [pair.2] at bound
  · push Not at allThree
    obtain ⟨z,hz,ht⟩ := allThree
    let vM : Valuation M ℤᵐ⁰ := v.comap M.val.toRingHom
    have image (a : B) (ha : a ≠ 0) : ∃ n : ℤ, vM (algebraMap B M a) = exp (3*n) :=
      base_values p hp a ha
    have hzv : vM z = exp (z : RatFunc K).intDegree := by
      change RatFunc.inftyValuation K (z : RatFunc K) = _
      rw [RatFunc.inftyValuation_apply,RatFunc.inftyValuation_of_nonzero _ (by exact_mod_cast hz)]
    have bound := (three_powers vM image z hzv ht).fintype_card_le_finrank
    change Fintype.card (Fin 3) ≤ finrank B M at bound
    simp [pair.1] at bound

#print axioms noIntermediate
end RankTwo.QuarticSymbol
