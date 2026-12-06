import AlgebraicAnalysis.DifferentialOperators.Basic
import Mathlib.RingTheory.Coprime.Basic

namespace CubicComponentBalance
open AlgebraicAnalysis.DifferentialOperators

/-- A finite-order operator commuting with multiplication by fg preserves
each component ideal when f and g are coprime. The induction differentiates
the complementary factor and so lowers the differential order. -/
theorem preserves_coprime_factor {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (f g : R) (coprime : IsCoprime f g) (n : ℕ) (T : Module.End K R)
    (hn : T ∈ order n) (hr : ∀ a, T ((f*g)*a) = (f*g)*T a) (a : R) :
    f ∣ T (f*a) := by
  induction n generalizing T with
  | zero =>
    rw [(mem_order_zero_iff_eq_multiplication T).mp hn]
    exact ⟨T 1*a, by simp [mul_left_comm, mul_assoc]⟩
  | succ n ih =>
    have hc (b : R) : commutator T g (f*g*b) = f*g*commutator T g b := by
      simp only [commutator_apply]
      rw [show g*(f*g*b) = (f*g)*(g*b) by ac_rfl, hr, hr, mul_sub]
      ac_rfl
    have hd := ih (commutator T g) ((mem_order_succ_iff T n).mp hn g) hc
    apply coprime.dvd_of_dvd_mul_left
    have he : g*T (f*a) = (f*g)*T a - commutator T g (f*a) := by
      rw [commutator_apply, show g*(f*a) = (f*g)*a by ac_rfl, hr]
      abel
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_right f g) _) hd

end CubicComponentBalance
