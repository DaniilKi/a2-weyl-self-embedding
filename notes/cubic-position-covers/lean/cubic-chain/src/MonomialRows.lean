import FormalOperatorRows

namespace FormalOperatorRows

open PowerSeries
variable {K : Type*} [Field K]

/-- The exact monomial action of a single term c X^a D^j. The falling
factorial is zero when the derivative runs past the input degree. -/
theorem term_on_monomial (a j i : ℕ) (c e : K) :
    monomial a c * ((PowerSeries.derivative (R := K))^[j] (monomial i e)) =
    monomial (a+(i-j)) (c*((i.descFactorial j : K)*e)) := by
  have h : (PowerSeries.derivative (R := K))^[j] (monomial i e) =
      monomial (i-j) ((i.descFactorial j : K)*e) := by
    ext k
    rw [coeff_iterate_derivative,coeff_monomial,coeff_monomial]
    by_cases hk : k+j=i
    · subst i
      simp [Nat.add_descFactorial_eq_ascFactorial]
    · by_cases hi : j ≤ i
      · have hne : k ≠ i-j := by omega
        simp [hk,hne]
      · simp [hk,Nat.descFactorial_of_lt (Nat.lt_of_not_ge hi)]
  rw [h,monomial_mul_monomial]

/-- Both orders of composition on genuine power series. Subtraction of
these two terms gives the row used to form the commutator. -/
theorem composition_on_monomial (a j b k i : ℕ) (c e u : K) :
    monomial a c * ((PowerSeries.derivative (R := K))^[j]
      (monomial b e * ((PowerSeries.derivative (R := K))^[k] (monomial i u)))) =
    monomial (a+((b+(i-k))-j))
      (c*(((b+(i-k)).descFactorial j : K)*(e*((i.descFactorial k : K)*u)))) := by
  rw [term_on_monomial,term_on_monomial]

end FormalOperatorRows

#print axioms FormalOperatorRows.term_on_monomial
#print axioms FormalOperatorRows.composition_on_monomial
