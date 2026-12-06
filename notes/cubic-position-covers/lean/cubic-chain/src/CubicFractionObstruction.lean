import CubicChartReduction

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis.Weyl

private theorem cancel_left_power {M : Type*} [MonoidWithZero M] (L X b : M)
    (h : L*X = 1) (d : ℕ) (hz : X^d*b = 0) : b = 0 := by
  induction d with
  | zero => simpa using hz
  | succ d ih =>
    apply ih
    have he := congrArg (L * ·) hz
    simpa [pow_succ', mul_assoc, ← mul_assoc L X, h] using he

/-- After clearing denominators, the relation A = x^(d+1) B forces both
constant Weyl coefficients to vanish. This is impossible for a primitive
presentation, where at least one coefficient survives at r=0. -/
theorem constant_terms_vanish (φ : WeylAlg ℚ 1 →ₐ[ℚ] longitudinal)
    (a b : WeylAlg ℚ 1) (A' B' : longitudinal) (d : ℕ)
    (eqn : φ a + coefficient (x*y)*A' =
      (coefficient x)^(d+1) * (φ b + coefficient (x*y)*B')) :
    a = 0 ∧ b = 0 := by
  let ρx := componentReduction x (Or.inl rfl)
  let ρy := componentReduction y (Or.inr rfl)
  let := Simplicity.isSimpleRing_weylAlg ℚ 1
  let := residue_nontrivial x (Or.inl rfl)
  let := residue_nontrivial y (Or.inr rfl)
  have hx := congrArg ρx eqn
  have ha : a = 0 := by
    apply (ρx.comp φ).toRingHom.injective
    simpa [ρx, map_add, map_mul, map_pow, reduce_parameter, reduce_x_zero] using hx
  refine ⟨ha, ?_⟩
  have hy := congrArg ρy eqn
  have hz : (ρy (coefficient x))^(d+1)*ρy (φ b) = 0 := by
    have ry : ρy (coefficient x) * ρy (coefficient y) = 0 := by
      rw [← map_mul, ← map_mul]; exact reduce_parameter y _
    simpa only [ha, map_add, map_mul, map_pow, map_zero, ry, zero_mul, add_zero] using hy.symm
  apply (ρy.comp φ).toRingHom.injective
  simpa using cancel_left_power _ _ _ reduce_x_left_inverse (d+1) hz

private theorem parameter_ne_zero : x*y ≠ 0 := by
  intro he
  have h := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)) he
  norm_num [x, y, q, map_ofNat] at h

private theorem cancel_parameter {U V : longitudinal}
    (h : coefficient (x*y)*U = coefficient (x*y)*V) : U = V := by
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  have e := congrArg (fun T : longitudinal => T.val a) h
  exact mul_left_cancel₀ parameter_ne_zero e

/-- Evaluate a polynomial in r with Weyl polynomials as coefficients. -/
noncomputable def evaluate (φ : WeylAlg ℚ 1 →ₐ[ℚ] longitudinal) :
    List (WeylAlg ℚ 1) → longitudinal
  | [] => 0
  | a :: as => φ a + coefficient (x*y)*evaluate φ as

/-- No right fraction of two such polynomials, with nonzero denominator,
can equal any positive power of x. Lists may have different lengths. -/
theorem no_position_fraction (φ : WeylAlg ℚ 1 →ₐ[ℚ] longitudinal) (d : ℕ)
    (as bs : List (WeylAlg ℚ 1))
    (he : evaluate φ as = coefficient x ^ (d+1) * evaluate φ bs) :
    evaluate φ bs = 0 := by
  have comm : Commute (coefficient x ^ (d+1)) (coefficient (x*y)) :=
    ((Commute.all x (x*y)).map coefficient).pow_left _
  induction as generalizing bs with
  | nil =>
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have h := constant_terms_vanish φ 0 b 0 (evaluate φ bs) d (by simpa [evaluate] using he)
      rw [evaluate, h.2, map_zero, zero_add]
      simp only [evaluate, h.2, map_zero, zero_add] at he
      rw [← mul_assoc, comm.eq, mul_assoc] at he
      have ht := cancel_parameter (U := 0) (V := coefficient x ^ (d+1)*evaluate φ bs)
        (by simpa [evaluate] using he)
      rw [ih ht, mul_zero]
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have h := constant_terms_vanish φ a b (evaluate φ as) (evaluate φ bs) d he
      simp only [evaluate, h.1, h.2, map_zero, zero_add] at he ⊢
      rw [← mul_assoc, comm.eq, mul_assoc] at he
      rw [ih bs (cancel_parameter he), mul_zero]

end CubicComponentBalance.Chart
