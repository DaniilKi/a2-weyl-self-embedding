import CubicRegularPositions
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative

namespace CubicComponentBalance.Chart
open MvPolynomial
noncomputable section

instance regularPositionsCommRing : CommRing regularPositions where
  __ := (inferInstance : Ring regularPositions)
  mul_comm a b := Subtype.ext (positions_commute (regularPositions_le a.property) (regularPositions_le b.property)).eq

def chartToRegular : A →+* regularPositions := chartScalar.codRestrict regularPositions regularScalar

theorem regular_x_unit : IsUnit (chartToRegular x) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨genericPosition,regularInverse⟩,Subtype.ext ?_⟩
  exact mul_inv_cancel₀ (scalar_ne (by simp [x]))

def fromAway : Localization.Away x →+* regularPositions := IsLocalization.Away.lift x regular_x_unit

theorem fromAway_chart (a : A) : fromAway (algebraMap A (Localization.Away x) a) = chartToRegular a :=
  IsLocalization.Away.lift_eq _ _ _

theorem fromAway_bijective : Function.Bijective fromAway := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨n,a,eqn⟩ := IsLocalization.Away.surj x z
    have e := congrArg fromAway eqn
    rw [map_mul,map_pow,fromAway_chart,fromAway_chart,hz,zero_mul] at e
    have ha : a=0 := by
      by_contra hn
      exact scalar_ne hn (congrArg Subtype.val e.symm)
    rw [ha,map_zero] at eqn
    exact (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away x) x n).mul_right_cancel
      (eqn.trans (zero_mul _).symm)
  · intro a
    let f := regularPositions.subtype.comp fromAway
    have cover : regularPositions ≤ f.range := by
      apply Subring.closure_le.mpr
      rintro z (rfl | ⟨b,rfl⟩)
      · refine ⟨IsLocalization.Away.invSelf x,?_⟩
        have h := congrArg f (IsLocalization.Away.mul_invSelf (S := Localization.Away x) x)
        rw [map_mul,map_one] at h
        rw [show f (algebraMap A (Localization.Away x) x) = chartScalar x from congrArg Subtype.val (fromAway_chart x)] at h
        apply mul_left_cancel₀ (scalar_ne (by simp [x]) : chartScalar x ≠ 0)
        exact h.trans (mul_inv_cancel₀ (scalar_ne (by simp [x]))).symm
      · exact ⟨algebraMap A (Localization.Away x) b,congrArg Subtype.val (fromAway_chart b)⟩
    obtain ⟨z,hz⟩ := cover a.property
    exact ⟨z,Subtype.ext hz⟩

def regularEquiv : Localization.Away x ≃+* regularPositions := RingEquiv.ofBijective fromAway fromAway_bijective

variable {K : Type*} [Field K] [CharZero K]
open PowerSeries

/-- At t=a≠0, t=a+z, x=t⁻¹ and q=(2t-rt²)/3. -/
def lineParameter (a : K) : PowerSeries K := PowerSeries.C a + PowerSeries.X

def chartGerm (r a : K) : A →+* PowerSeries K :=
  MvPolynomial.eval₂Hom ((PowerSeries.C (R := K)).comp (Rat.castHom K))
    ![(lineParameter a)⁻¹, PowerSeries.C (3 : K)⁻¹*(2*lineParameter a-PowerSeries.C r*(lineParameter a)^2)]

theorem chartGerm_x (r a : K) : chartGerm r a x = (lineParameter a)⁻¹ := by simp [chartGerm,x]

omit [CharZero K] in
theorem line_unit {a : K} (ha : a ≠ 0) : constantCoeff (lineParameter a) ≠ 0 := by simpa [lineParameter]

theorem chartGerm_x_unit (r : K) {a : K} (ha : a ≠ 0) : IsUnit (chartGerm r a x) := by
  rw [chartGerm_x,PowerSeries.isUnit_iff_constantCoeff,constantCoeff_inv]
  exact (inv_ne_zero (line_unit ha)).isUnit

def regularGerm (r a : K) (ha : a ≠ 0) : regularPositions →+* PowerSeries K :=
  (IsLocalization.Away.lift x (chartGerm_x_unit r ha) : Localization.Away x →+* PowerSeries K).comp
    regularEquiv.symm.toRingHom

theorem regularGerm_chart (r a : K) (ha : a ≠ 0) (b : A) :
    regularGerm r a ha (chartToRegular b) = chartGerm r a b := by
  rw [← fromAway_chart]
  change IsLocalization.Away.lift x (chartGerm_x_unit r ha) (regularEquiv.symm (regularEquiv (algebraMap A (Localization.Away x) b))) = _
  rw [RingEquiv.symm_apply_apply,IsLocalization.Away.lift_eq]

end
end CubicComponentBalance.Chart

