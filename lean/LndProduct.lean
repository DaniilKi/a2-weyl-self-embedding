import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharZero.Defs

/-!
# Locally nilpotent derivations of a noncommutative domain (Paper 01, Proposition 2, step 1)

Let `A` be a (noncommutative) domain of characteristic zero and `L : A →+ A` an additive map with the
Leibniz rule `L (a b) = L a * b + a * L b`, locally nilpotent (every element is killed by some power).
For `v ≠ 0` let `ν v` be the largest `n` with `L^n v ≠ 0`.

* `nu_mul` (as `top_mul`) : `ν (v w) = ν v + ν w`;
* `invariant_factors` : if `v w ≠ 0` and `L (v w) = 0` then `L v = 0` and `L w = 0`;
* `scalar_factor` : if `L s` is a nonzero scalar `c` (and `L` kills scalars) and `s = v w`, then `v` or `w` is a unit.

These are step 1 of Proposition 2 in Paper 01 (the product lemma, applied to `r = x y`), and the mechanism
behind Proposition 1(a).  In the paper the domain `A` is the centraliser `U` of `r` in `A_2(C)` or the graded
domain `U[τ]`; that these are domains over `C` carrying a locally nilpotent derivation is part of the paper's
argument and is NOT proved here.  Trust: pure Lean/Mathlib algebra; no model of the Weyl algebra enters.
-/

namespace LndProduct

variable {A : Type*} [Ring A]

/-- General Leibniz rule for an additive map satisfying the Leibniz rule. -/
theorem leibniz_iter (L : A →+ A) (h : ∀ a b, L (a * b) = L a * b + a * L b) (n : ℕ) (a b : A) :
    (⇑L)^[n] (a * b) =
      ∑ ij ∈ Finset.antidiagonal n, n.choose ij.1 • ((⇑L)^[ij.1] a * (⇑L)^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => (⇑L)^[i] a * (⇑L)^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, h, smul_add,
      Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [Nat.choose_symm_of_eq_add (Finset.mem_antidiagonal.1 hij).symm]

theorem iter_eq_zero_of_le (L : A →+ A) {v : A} {i : ℕ} (hv : (⇑L)^[i + 1] v = 0) {k : ℕ}
    (hk : i + 1 ≤ k) : (⇑L)^[k] v = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, Function.iterate_add_apply, hv]
  exact Function.iterate_fixed (map_zero L) m

/-- Locally nilpotent. -/
def LocNil (L : A →+ A) : Prop := ∀ a, ∃ n, (⇑L)^[n] a = 0

theorem nu_exists (L : A →+ A) (hl : LocNil L) {a : A} (ha : a ≠ 0) :
    ∃ i, (⇑L)^[i] a ≠ 0 ∧ (⇑L)^[i + 1] a = 0 := by
  classical
  have hm : (⇑L)^[Nat.find (hl a)] a = 0 := Nat.find_spec (hl a)
  have hm0 : Nat.find (hl a) ≠ 0 := by
    intro h
    rw [h] at hm
    exact ha hm
  refine ⟨Nat.find (hl a) - 1, Nat.find_min (hl a) (by omega), ?_⟩
  have : Nat.find (hl a) - 1 + 1 = Nat.find (hl a) := by omega
  rw [this]
  exact hm

section Domain
variable [IsDomain A] [CharZero A]

theorem top_mul (L : A →+ A) (h : ∀ a b, L (a * b) = L a * b + a * L b) {v w : A} {i j : ℕ}
    (hv : (⇑L)^[i] v ≠ 0) (hv' : (⇑L)^[i + 1] v = 0) (hw : (⇑L)^[j] w ≠ 0)
    (hw' : (⇑L)^[j + 1] w = 0) :
    (⇑L)^[i + j] (v * w) ≠ 0 ∧ (⇑L)^[i + j + 1] (v * w) = 0 := by
  constructor
  · rw [leibniz_iter L h, Finset.sum_eq_single (i, j)]
    · rw [nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') (mul_ne_zero hv hw)
    · intro ⟨k, l⟩ hkl hne
      have hs : k + l = i + j := Finset.mem_antidiagonal.mp hkl
      by_cases hk : i + 1 ≤ k
      · simp [iter_eq_zero_of_le L hv' hk]
      · have hl : j + 1 ≤ l := by
          by_contra hl
          apply hne
          have : k = i := by omega
          have : l = j := by omega
          simp_all
        simp [iter_eq_zero_of_le L hw' hl]
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
  · rw [leibniz_iter L h]
    apply Finset.sum_eq_zero
    intro ⟨k, l⟩ hkl
    have hs : k + l = i + j + 1 := Finset.mem_antidiagonal.mp hkl
    by_cases hk : i + 1 ≤ k
    · simp [iter_eq_zero_of_le L hv' hk]
    · have hl : j + 1 ≤ l := by omega
      simp [iter_eq_zero_of_le L hw' hl]

/-- Factors of an invariant nonzero product are invariant. -/
theorem invariant_factors (L : A →+ A) (h : ∀ a b, L (a * b) = L a * b + a * L b) (hl : LocNil L)
    {v w : A} (hvw : v * w ≠ 0) (hL : L (v * w) = 0) : L v = 0 ∧ L w = 0 := by
  have hv0 : v ≠ 0 := fun e => hvw (by simp [e])
  have hw0 : w ≠ 0 := fun e => hvw (by simp [e])
  obtain ⟨i, hi, hi'⟩ := nu_exists L hl hv0
  obtain ⟨j, hj, hj'⟩ := nu_exists L hl hw0
  have key := top_mul L h hi hi' hj hj'
  have hij : i + j = 0 := by
    by_contra hne
    apply key.1
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [hm, Function.iterate_succ_apply, hL]
    exact Function.iterate_fixed (map_zero L) m
  have hi0 : i = 0 := by omega
  have hj0 : j = 0 := by omega
  subst hi0 hj0
  exact ⟨by simpa using hi', by simpa using hj'⟩

end Domain

section Scalar
variable [IsDomain A] [CharZero A] {k : Type*} [Field k] [Algebra k A]

/-- If `L s` is a nonzero scalar and `s = v w`, then one of the factors is a unit. -/
theorem scalar_factor (L : A →+ A) (h : ∀ a b, L (a * b) = L a * b + a * L b) (hl : LocNil L)
    (hk : ∀ c : k, L (algebraMap k A c) = 0) {c : k} (hc : c ≠ 0) {v w : A}
    (hs : L (v * w) = algebraMap k A c) : IsUnit v ∨ IsUnit w := by
  have hcA : algebraMap k A c ≠ 0 := (map_ne_zero (algebraMap k A)).mpr hc
  have hv0 : v ≠ 0 := fun e => hcA (by rw [← hs, e]; simp)
  have hw0 : w ≠ 0 := fun e => hcA (by rw [← hs, e]; simp)
  obtain ⟨i, hi, hi'⟩ := nu_exists L hl hv0
  obtain ⟨j, hj, hj'⟩ := nu_exists L hl hw0
  have key := top_mul L h hi hi' hj hj'
  have h1 : L (v * w) ≠ 0 := by rw [hs]; exact hcA
  have h2 : (⇑L)^[1 + 1] (v * w) = 0 := by
    show L (L (v * w)) = 0
    rw [hs]; exact hk c
  have hij : i + j = 1 := by
    by_contra hne
    rcases Nat.lt_or_ge (i + j) 1 with hlt | hge
    · have h0 : i + j = 0 := by omega
      have h3 := key.2
      rw [h0] at h3
      exact h1 (by simpa using h3)
    · exact key.1 (iter_eq_zero_of_le L (i := 1) h2 (by omega))
  have hcinv : algebraMap k A c⁻¹ * algebraMap k A c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    have hLv : L v = 0 := by simpa using hi'
    rw [h, hLv, zero_mul, zero_add] at hs
    have hr : v * (algebraMap k A c⁻¹ * L w) = 1 := by
      calc v * (algebraMap k A c⁻¹ * L w) = (v * algebraMap k A c⁻¹) * L w := (mul_assoc _ _ _).symm
        _ = (algebraMap k A c⁻¹ * v) * L w := by rw [← Algebra.commutes]
        _ = algebraMap k A c⁻¹ * (v * L w) := mul_assoc _ _ _
        _ = 1 := by rw [hs, hcinv]
    have hl' : (algebraMap k A c⁻¹ * L w) * v = 1 := by
      apply mul_left_cancel₀ hv0
      rw [← mul_assoc, hr, one_mul, mul_one]
    exact ⟨⟨v, _, hr, hl'⟩, rfl⟩
  · right
    have hLw : L w = 0 := by simpa using hj'
    rw [h, hLw, mul_zero, add_zero] at hs
    have hl' : (algebraMap k A c⁻¹ * L v) * w = 1 := by
      rw [mul_assoc, hs, hcinv]
    have hr : w * (algebraMap k A c⁻¹ * L v) = 1 := by
      apply mul_right_cancel₀ hw0
      rw [mul_assoc, hl', mul_one, one_mul]
    exact ⟨⟨w, _, hr, hl'⟩, rfl⟩

end Scalar

end LndProduct

#print axioms LndProduct.leibniz_iter
#print axioms LndProduct.top_mul
#print axioms LndProduct.invariant_factors
#print axioms LndProduct.scalar_factor
