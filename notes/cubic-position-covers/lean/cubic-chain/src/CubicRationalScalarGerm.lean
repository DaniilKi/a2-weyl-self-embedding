import CubicChartGerm
import CubicPrincipalPullback
import Mathlib.RingTheory.Localization.FractionRing

namespace CubicComponentBalance.Chart
open CubicScaledOre PowerSeries
noncomputable section

instance positionFieldComm : Field positionField where
  __ := (inferInstance : DivisionRing positionField)
  mul_comm a b := Subtype.ext (positions_commute a.property b.property).eq

def positionInclusion : regularPositions →+* positionField := Subring.inclusion regularPositions_le

theorem positionInclusion_injective : Function.Injective positionInclusion :=
  Subring.inclusion_injective regularPositions_le

def positionFractions : FractionRing regularPositions →+* positionField :=
  IsFractionRing.lift positionInclusion_injective

theorem positionFractions_surjective : Function.Surjective positionFractions := by
  let f := positionField.subtype.comp positionFractions
  have cover : positionField ≤ f.fieldRange := by
    apply Subfield.closure_le.mpr
    rintro a ⟨b,rfl⟩
    refine ⟨algebraMap _ _ (chartToRegular b),?_⟩
    exact congrArg Subtype.val (IsFractionRing.lift_algebraMap positionInclusion_injective _)
  intro a
  obtain ⟨z,eq⟩ := cover a.property
  exact ⟨z,Subtype.ext eq⟩

def positionFractionEquiv : FractionRing regularPositions ≃+* positionField :=
  RingEquiv.ofBijective positionFractions ⟨positionFractions.injective,positionFractions_surjective⟩

variable {K : Type*} [Field K]
def formalScalars (K : Type*) [Field K] (m : ℕ) : Subfield (LocalDivision K m) :=
  Subfield.closure (Set.range (seriesEmbedding m))

private theorem commute_series_closure (m : ℕ) (a : LocalDivision K m)
    (gens : ∀ b, Commute a (seriesEmbedding m b)) (z : formalScalars K m) : Commute a z.val := by
  obtain ⟨z,hz⟩ := z
  induction hz using Subfield.closure_induction with
  | mem b hb => obtain ⟨v,rfl⟩ := hb; exact gens v
  | one => exact Commute.one_right _
  | add _ _ _ _ ih jh => exact ih.add_right jh
  | mul _ _ _ _ ih jh => exact ih.mul_right jh
  | neg _ _ ih => exact ih.neg_right
  | inv _ _ ih => exact ih.inv_right₀

instance formalScalarsField (m : ℕ) : Field (formalScalars K m) where
  __ := (inferInstance : DivisionRing (formalScalars K m))
  mul_comm a b := by
    apply Subtype.ext
    apply commute_series_closure m _ _ b
    intro v
    apply Commute.symm
    exact commute_series_closure m _ (fun w => (Commute.all v w).map _) a

def scalarSeries (m : ℕ) : PowerSeries K →+* formalScalars K m :=
  (seriesEmbedding m).codRestrict (formalScalars K m).toSubring (fun b => Subfield.subset_closure ⟨b,rfl⟩)

theorem scalarSeries_injective (m : ℕ) : Function.Injective (scalarSeries (K := K) m) :=
  fun _ _ e => seriesEmbedding_injective m (congrArg Subtype.val e)

/-- An injective regular specialization extends to all rational positions, including poles. -/
def fractionGerm (g : regularPositions →+* PowerSeries K) (faithful : Function.Injective g) (m : ℕ) :
    positionField →+* formalScalars K m :=
  (IsFractionRing.lift (g := (scalarSeries m).comp g) ((scalarSeries_injective m).comp faithful) :
    FractionRing regularPositions →+* formalScalars K m).comp positionFractionEquiv.symm.toRingHom

theorem fractionGerm_regular (g : regularPositions →+* PowerSeries K) (faithful : Function.Injective g) (m : ℕ)
    (z : regularPositions) : fractionGerm g faithful m (positionInclusion z) = scalarSeries m (g z) := by
  have e : positionFractionEquiv (algebraMap regularPositions (FractionRing regularPositions) z) = positionInclusion z :=
    IsFractionRing.lift_algebraMap positionInclusion_injective z
  rw [← e]
  change IsFractionRing.lift (g := (scalarSeries m).comp g) ((scalarSeries_injective m).comp faithful)
    (positionFractionEquiv.symm (positionFractionEquiv _)) = _
  rw [RingEquiv.symm_apply_apply]
  exact IsFractionRing.lift_algebraMap (g := (scalarSeries m).comp g) ((scalarSeries_injective m).comp faithful) z

end
end CubicComponentBalance.Chart

