import CubicFormalTrace

namespace CubicRotationTrace
open PowerSeries FormalOperatorRows
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem derivative_monomial (j n : ℕ) :
    (derivative (R := K))^[j] (monomial n 1) =
      monomial (n-j) (n.descFactorial j : K) := by
  have h := term_on_monomial 0 j n (1 : K) 1
  simpa [show monomial 0 (1 : K) = 1 by simp [monomial_eq_C_mul_X_pow]] using h

/-- Characteristic zero makes the normal coefficients recoverable by testing
successive monomials. The j-th test has diagonal entry j!. -/
theorem normal_coefficients_unique {m : ℕ} (a b : Fin (m+1) → PowerSeries K)
    (he : ∀ f, act a f = act b f) (j : Fin (m+1)) : a j = b j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have h := sub_eq_zero.mpr (he (monomial j 1))
    simp only [act, ← Finset.sum_sub_distrib, ← sub_mul, derivative_monomial] at h
    rw [Finset.sum_eq_single j] at h
    · rw [Nat.sub_self,Nat.descFactorial_self,monomial_eq_C_mul_X_pow,pow_zero,mul_one] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by
        intro hz
        have hz' := congrArg (coeff (R := K) 0) hz
        simpa [Nat.factorial_ne_zero] using hz'))
    · intro i _ hij
      by_cases hlt : i < j
      · simp [ih i hlt]
      · have hj : j.val < i.val := by have := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij); exact this
        simp [Nat.descFactorial_of_lt hj]
    · simp

private theorem derivative_rescale (w : K) (j : ℕ) (f : PowerSeries K) :
    derivative^[j] (rescale w f) = C (w^j)*rescale w (derivative^[j] f) := by
  ext n
  simp only [coeff_C_mul,coeff_iterate_derivative,coeff_rescale,pow_add]
  ring

/-- Commuting with the actual coordinate rotation implies the coefficient
support that enters the local trace calculation. -/
theorem support_of_commuting {m : ℕ} (w : K) (hw : w ≠ 0) (a : Fin (m+1) → PowerSeries K)
    (comm : ∀ f, rescale w (act a f) = act a (rescale w f)) :
    ∀ j, rotationSupport w (a j) j := by
  let b (j : Fin (m+1)) := C ((w^j.val)⁻¹) * rescale w (a j)
  have conj (f : PowerSeries K) : act b (rescale w f) = rescale w (act a f) := by
    simp only [act,map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [derivative_rescale]
    change (C ((w^j.val)⁻¹)*rescale w (a j))*(C (w^j.val)*_) = _
    rw [mul_mul_mul_comm, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hw),map_one,one_mul]
  have eqn (f : PowerSeries K) : act b f = act a f := by
    have h := (conj (rescale w⁻¹ f)).trans (comm _)
    simpa [rescale_rescale,hw] using h
  intro j i hi
  have h := congrArg (coeff (R := K) i) (normal_coefficients_unique b a eqn j)
  change coeff i (C ((w^j.val)⁻¹)*rescale w (a j)) = _ at h
  rw [coeff_C_mul,coeff_rescale,← mul_assoc] at h
  have h1 : (w^j.val)⁻¹*w^i = 1 := mul_right_cancel₀ hi (h.trans (one_mul _).symm)
  calc w^i = w^j.val*((w^j.val)⁻¹*w^i) := (mul_inv_cancel_left₀ (pow_ne_zero _ hw) _).symm
       _ = w^j.val := by rw [h1,mul_one]

theorem rotation_no_regular_unit_commutator {m k : ℕ} (w : K) (hw : w ≠ 1) (hw0 : w ≠ 0)
    (a : Fin (m+1) → PowerSeries K) (b : Fin (k+1) → PowerSeries K)
    (ha : ∀ f, rescale w (act a f) = act a (rescale w f))
    (hb : ∀ f, rescale w (act b f) = act b (rescale w f)) :
    ¬ ∀ f, act a (act b f) - act b (act a f) = f :=
  no_unit_bracket w hw hw0 a b (support_of_commuting w hw0 a ha) (support_of_commuting w hw0 b hb)

end
end CubicRotationTrace
