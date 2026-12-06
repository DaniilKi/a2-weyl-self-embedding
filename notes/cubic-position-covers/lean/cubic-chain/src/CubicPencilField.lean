import CubicFaithfulGerm
import CubicRationalScalarGerm
import Mathlib.FieldTheory.RatFunc.AsPolynomial

namespace CubicComponentBalance.Chart
noncomputable section

theorem pencil_injective : Function.Injective pencil :=
  by
    apply pencil_injective_at (r := (RatFunc.X : RatFunc ℚ))
    rw [Subsingleton.elim (DivisionRing.toRatAlgebra : Algebra ℚ (RatFunc ℚ)) (RatFunc.instAlgebraOfPolynomial ℚ ℚ)]
    exact RatFunc.transcendental_X

/-- The original regular scalar chart is exactly the Laurent polynomial ring
in the source parameter t, over the polynomial base in r. -/
def pencilRegularEquiv : Localization.Away x ≃+* regularPositions :=
  RingEquiv.ofBijective pencilAway ⟨by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨n,b,eqn⟩ := IsLocalization.Away.surj x z
    have zero := congrArg pencilAway eqn
    rw [map_mul,hz,zero_mul,pencil_chart] at zero
    have bz := pencil_injective (zero.symm.trans (map_zero pencil).symm)
    rw [bz,map_zero] at eqn
    exact (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away x) x n).mul_right_cancel
      (eqn.trans (zero_mul _).symm), pencil_surjective⟩

def pencilFieldMap : FractionRing A →+* positionField :=
  IsFractionRing.lift (g := positionInclusion.comp pencil) (positionInclusion_injective.comp pencil_injective)

theorem pencilField_eval (a : A) :
    pencilFieldMap (algebraMap A (FractionRing A) a) = positionInclusion (pencil a) :=
  IsFractionRing.lift_algebraMap (g := positionInclusion.comp pencil) (positionInclusion_injective.comp pencil_injective) a

private theorem pencil_regular_member (a : regularPositions) : positionInclusion a ∈ pencilFieldMap.fieldRange := by
  let F := pencilFieldMap.fieldRange
  have inc (b : A) : positionInclusion (pencil b) ∈ F := ⟨_,pencilField_eval b⟩
  obtain ⟨z,rfl⟩ := pencil_surjective a
  obtain ⟨n,b,H⟩ := IsLocalization.Away.surj x z
  have id := congrArg (positionInclusion.comp pencilAway) H
  change positionInclusion (pencilAway (z*_)) = positionInclusion (pencilAway _) at id
  simp only [map_mul,map_pow,pencil_chart] at id
  have nx : pencil x ≠ 0 := (map_ne_zero_iff _ pencil_injective).mpr (by simp [x])
  have nz := pow_ne_zero n ((map_ne_zero_iff _ positionInclusion_injective).mpr nx)
  rw [eq_div_iff nz |>.mpr id]
  exact F.div_mem (inc b) (F.pow_mem (inc x) _)

theorem pencilField_surjective : Function.Surjective pencilFieldMap := by
  intro a
  obtain ⟨z,rfl⟩ := positionFractions_surjective a
  obtain ⟨b,d,_,H⟩ := IsFractionRing.div_surjective regularPositions z
  rw [← H,map_div₀]
  apply pencilFieldMap.fieldRange.div_mem
  · change positionFractions (algebraMap _ _ b) ∈ pencilFieldMap.fieldRange
    rw [positionFractions,IsFractionRing.lift_algebraMap]
    exact pencil_regular_member b
  · change positionFractions (algebraMap _ _ d) ∈ pencilFieldMap.fieldRange
    rw [positionFractions,IsFractionRing.lift_algebraMap]
    exact pencil_regular_member d

/-- The rational position field has exactly the two independent generators
t and r; its field of fractions has the indicated distinguished coordinates. -/
def pencilFieldEquiv : FractionRing A ≃+* positionField :=
  RingEquiv.ofBijective pencilFieldMap ⟨pencilFieldMap.injective,pencilField_surjective⟩

end
end CubicComponentBalance.Chart
