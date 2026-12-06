import CubicFaithfulGerm
import CubicRationalScalarGerm
import CubicGlobalGerm

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis OreDivision OreAssociativity CubicOreDescent PowerSeries CubicScaledOre CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A geometrically generic interior source point with an inverse formal parameter change. -/
structure SourceGerm (K : Type*) [Field K] [CharZero K] where
  r : K
  generic : Transcendental ℚ r
  a : K
  interior : a ≠ 0
  S : PowerSeries K
  T : PowerSeries K
  hs : HasSubst S
  ht : HasSubst T
  st : S.subst T = X
  ts : T.subst S = X

namespace SourceGerm
attribute [-instance] positionFieldComm
set_option maxHeartbeats 300000
variable (c : SourceGerm K)

private def changeSeries : PowerSeries K →+* PowerSeries K :=
  (substAlgHom (R := K) c.ht).toRingHom.copy (fun f => f.subst c.T) (coe_substAlgHom c.ht).symm

private theorem changeSeries_injective : Function.Injective c.changeSeries := by
  intro a b eqn
  have eq : a.subst c.T = b.subst c.T := eqn
  have e := congrArg (fun f : PowerSeries K => f.subst c.S) eq
  simpa only [subst_comp_subst_apply c.ht c.hs,c.ts,X_subst] using e

def onRegular : regularPositions →+* PowerSeries K := c.changeSeries.comp (regularGerm c.r c.a c.interior)

theorem onRegular_injective : Function.Injective c.onRegular :=
  c.changeSeries_injective.comp (regularGerm_injective c.generic c.a c.interior)

def onPositions (m : ℕ) : positionField →+* LocalDivision K m :=
  (formalScalars K m).subtype.comp (fractionGerm c.onRegular c.onRegular_injective m)

theorem onPositions_regular (m : ℕ) (b : regularPositions) :
    c.onPositions m (positionInclusion b) = seriesEmbedding m ((regularGerm c.r c.a c.interior b).subst c.T) :=
  congrArg (fun v : formalScalars K m => v.val) (fractionGerm_regular c.onRegular c.onRegular_injective m b)

theorem source_stable : Stable positionField genericDerivative := fun _ ha => positionDerivative_mem ha
abbrev sourceDerivation := restriction positionField genericDerivative source_stable

theorem positions_fraction (z : positionField) :
    ∃ a b : regularPositions, b ≠ 0 ∧ z*positionInclusion b=positionInclusion a := by
  obtain ⟨w,rfl⟩ := positionFractions_surjective z
  obtain ⟨a,b,hb,hw⟩ := IsFractionRing.div_surjective regularPositions w
  have nz := mem_nonZeroDivisors_iff_ne_zero.mp hb
  refine ⟨a,b,nz,?_⟩
  rw [← hw,map_div₀]
  change positionFractions _ / positionFractions _ * positionInclusion b = _
  have incl (v : regularPositions) : positionFractions (algebraMap _ _ v)=positionInclusion v := by
    let : Field positionField := positionFieldComm
    exact IsFractionRing.lift_algebraMap positionInclusion_injective v
  rw [incl,incl,div_mul_cancel₀ _ ((map_ne_zero_iff _ positionInclusion_injective).mpr nz)]

private theorem inclusion_val (b : regularPositions) : (positionInclusion b : Ambient) = b :=
  Subring.coe_inclusion regularPositions_le b

private theorem restriction_val {D : Type*} [DivisionRing D] (E : Subfield D) (V : D) (stable : Stable E V) (a : E) :
    (restriction E V stable a : D) = V*a-a*V := rfl

theorem source_regular (b : regularPositions) :
    sourceDerivation (positionInclusion b) = positionInclusion (coefficientDerivation b) :=
  by
    apply Subtype.ext
    rw [inclusion_val,restriction_val,inclusion_val]
    rfl

end SourceGerm
end
end CubicComponentBalance.Chart
