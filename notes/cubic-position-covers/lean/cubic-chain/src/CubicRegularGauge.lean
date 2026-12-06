import CubicPrincipalPullback
import Mathlib.RingTheory.PowerSeries.Exp

namespace CubicRamification
open PowerSeries CubicScaledOre
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A regular twisting form can be removed by multiplication by an invertible
regular power series. Its logarithmic derivative is the twist. -/
theorem regular_integrating_factor (R : PowerSeries K) :
    ∃ g : PowerSeries K, constantCoeff g = 1 ∧ derivative g = g * R := by
  let A := PowerSeries.mk (fun n => match n with
    | 0 => (0 : K)
    | j+1 => coeff j R / (j+1 : K))
  have az : constantCoeff A = 0 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_mk _ _
  have deriv : derivative A = R := by
    ext n
    rw [coeff_derivative]
    change coeff (n+1) (PowerSeries.mk _) * _ = _
    rw [coeff_mk]
    exact div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero n)
  refine ⟨(exp K).subst A,?_,?_⟩
  · exact (constantCoeff_subst_of_constantCoeff_zero az _).trans (by simp)
  · rw [derivative_subst (HasSubst.of_constantCoeff_zero' az),derivative_exp,deriv]

/-- Conjugation by the integrating factor sends the regular shifted
derivative back to the ordinary derivative inside the local division ring. -/
theorem regular_gauge (m : ℕ) (R : PowerSeries K) :
    ∃ g : PowerSeries K, constantCoeff g = 1 ∧
      seriesEmbedding m g * (localDerivative K m + seriesEmbedding m R) * (seriesEmbedding m g)⁻¹ =
        localDerivative K m := by
  obtain ⟨g,unit,deriv⟩ := regular_integrating_factor R
  refine ⟨g,unit,?_⟩
  have gn : g ≠ 0 := by intro h; simp [h] at unit
  have nz := (map_ne_zero_iff _ (seriesEmbedding_injective m)).mpr gn
  have eqn := localDerivative_on_series m g
  change localDerivative K m * seriesEmbedding m g - seriesEmbedding m g * localDerivative K m = _ at eqn
  rw [deriv,map_mul] at eqn
  rw [mul_add,← eqn]
  have H (x y : LocalDivision K m) : x+(y-x)=y := by abel
  rw [H,mul_inv_cancel_right₀ nz]

end
end CubicRamification
