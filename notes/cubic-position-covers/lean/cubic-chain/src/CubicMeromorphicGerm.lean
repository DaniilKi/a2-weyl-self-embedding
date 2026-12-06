import CubicRationalScalarGerm
import CubicPolarNormalization

namespace CubicComponentBalance.Chart
open CubicRamification CubicScaledOre PowerSeries
noncomputable section
variable {K : Type*} [Field K]
def meromorphicLocal (m : ℕ) : Meromorphic K →+* LocalDivision K m :=
  (formalScalars K m).subtype.comp (IsFractionRing.lift (scalarSeries_injective m))

theorem meromorphic_series (m : ℕ) (f : PowerSeries K) :
    meromorphicLocal m (series K f) = seriesEmbedding m f :=
  congrArg (fun v : formalScalars K m => v.val) (IsFractionRing.lift_algebraMap (scalarSeries_injective m) f)

theorem meromorphic_target_scalar (m e : ℕ) (he : e ≠ 0) {τ : Meromorphic K}
    (h : τ ∈ expandedField K e he) : meromorphicLocal m τ ∈ targetScalars m e he := by
  have incl : expandedField K e he ≤ (targetScalars m e he).comap (meromorphicLocal m) := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨f,rfl⟩
    change meromorphicLocal m (series K (expand e he f)) ∈ targetScalars m e he
    rw [meromorphic_series]
    exact Subfield.subset_closure ⟨f,rfl⟩
  exact incl h

def meromorphicGerm (g : regularPositions →+* PowerSeries K) (hg : Function.Injective g) :
    positionField →+* Meromorphic K :=
  (IsFractionRing.lift (g := (series K).comp g)
    ((IsFractionRing.injective (PowerSeries K) (Meromorphic K)).comp hg) :
    FractionRing regularPositions →+* Meromorphic K).comp positionFractionEquiv.symm.toRingHom

theorem meromorphicGerm_at (g : regularPositions →+* PowerSeries K) (hg : Function.Injective g)
    (m : ℕ) (v : positionField) : meromorphicLocal m (meromorphicGerm g hg v) = (fractionGerm g hg m v).val := by
  let incl : Function.Injective ((series K).comp g) := (IsFractionRing.injective (PowerSeries K) (Meromorphic K)).comp hg
  let f : FractionRing regularPositions →+* Meromorphic K := IsFractionRing.lift incl
  let l : Meromorphic K →+* formalScalars K m := IsFractionRing.lift (scalarSeries_injective m)
  have eqn : l.comp f = IsFractionRing.lift (g := (scalarSeries m).comp g) ((scalarSeries_injective m).comp hg) := by
    apply IsFractionRing.ringHom_ext (A := regularPositions)
    intro a
    change l (f (algebraMap _ _ a)) = _
    dsimp only [l,f]
    rw [IsFractionRing.lift_algebraMap,IsFractionRing.lift_algebraMap]
    exact IsFractionRing.lift_algebraMap (scalarSeries_injective m) (g a)
  exact congrArg (fun x : formalScalars K m => x.val) (DFunLike.congr_fun eqn (positionFractionEquiv.symm v))

end
end CubicComponentBalance.Chart
