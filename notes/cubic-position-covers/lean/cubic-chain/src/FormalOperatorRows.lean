import Mathlib.RingTheory.PowerSeries.Derivative

namespace FormalOperatorRows

open PowerSeries

variable {K : Type*} [Field K]

noncomputable section

/-- Left-normal, bounded-order differential operators over K[[t]]. -/
def act {m : ℕ} (a : Fin (m+1) → PowerSeries K) (f : PowerSeries K) : PowerSeries K :=
  ∑ j, a j * ((PowerSeries.derivative (R := K))^[j.val] f)

/-- Coefficient n of an order-m operator reads the input only through n+m. -/
theorem local_action {m n : ℕ} (a : Fin (m+1) → PowerSeries K) (f g : PowerSeries K)
    (h : ∀ i ≤ n+m, coeff i f = coeff i g) : coeff n (act a f) = coeff n (act a g) := by
  simp only [act, map_sum, coeff_mul, coeff_iterate_derivative]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro v hv
  have hsum := Finset.mem_antidiagonal.mp hv
  have hj := j.isLt
  rw [h (v.2+j.val) (by omega)]

/-- To certify the full unit bracket it suffices to check each output row
on finite inputs, truncated at an explicit order depending on that row. -/
theorem full_bracket_from_rows {m k : ℕ} (a : Fin (m+1) → PowerSeries K)
    (b : Fin (k+1) → PowerSeries K)
    (rows : ∀ n (f : PowerSeries K), (∀ i > n+m+k, coeff i f = 0) →
      coeff n (act a (act b f) - act b (act a f)) = coeff n f) :
    ∀ f, act a (act b f) - act b (act a f) = f := by
  intro f
  apply PowerSeries.ext
  intro n
  let g : PowerSeries K := PowerSeries.mk (fun i => if i ≤ n+m+k then coeff i f else 0)
  have agree (i : ℕ) (hi : i ≤ n+m+k) : coeff i f = coeff i g := by simp [g,hi]
  have re := rows n g (by intro i hi; simp [g, Nat.not_le.mpr hi])
  have h₁ : coeff n (act a (act b f)) = coeff n (act a (act b g)) := by
    apply local_action
    intro i hi
    exact local_action _ _ _ (fun j hj => agree j (by omega))
  have h₂ : coeff n (act b (act a f)) = coeff n (act b (act a g)) := by
    apply local_action
    intro i hi
    exact local_action _ _ _ (fun j hj => agree j (by omega))
  simp only [map_sub] at re ⊢
  rw [h₁,h₂,re,← agree n (by omega)]

end

end FormalOperatorRows
