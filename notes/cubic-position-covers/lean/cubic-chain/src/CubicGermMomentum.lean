import CubicSourceGerm

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis OreDivision OreAssociativity CubicOreDescent PowerSeries CubicScaledOre CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

namespace SourceGerm
attribute [-instance] positionFieldComm
set_option maxHeartbeats 350000
variable (c : SourceGerm K)

theorem onPositions_derivative (m : ℕ) (z : positionField) :
    changedDerivative m c.S c.T * c.onPositions m z - c.onPositions m z * changedDerivative m c.S c.T =
    c.onPositions m (sourceDerivation z) := by
  let f := c.onPositions m
  let D := changedDerivative m c.S c.T
  let defect (v : positionField) := D*f v-f v*D-f (sourceDerivation v)
  have reg (b : regularPositions) : defect (positionInclusion b) = 0 := by
    unfold defect f
    rw [source_regular]
    rw [onPositions_regular,onPositions_regular,← regularGerm_derivative]
    exact sub_eq_zero.mpr (changed_action m c.S c.T _ c.ht c.st)
  have prod (a b : positionField) : defect (a*b)=defect a*f b+f a*defect b := by
    unfold defect
    rw [f.map_mul,sourceDerivation.leibniz,f.map_add,f.map_mul,f.map_mul]
    noncomm_ring
  obtain ⟨a,b,hb,e⟩ := positions_fraction z
  have d := congrArg defect e
  rw [prod,reg,reg,mul_zero,add_zero] at d
  have nz : f (positionInclusion b) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr ((map_ne_zero_iff _ positionInclusion_injective).mpr hb)
  exact sub_eq_zero.mp ((mul_eq_zero.mp d).resolve_right nz)

def localTarget (m : ℕ) : OreAmbient positionField (LocalDivision K m) sourceDerivation where
  embed := c.onPositions m
  x := changedDerivative m c.S c.T
  relation b := (sub_eq_iff_eq_add.mp (c.onPositions_derivative m b)).trans (add_comm _ _)

def onOperators (m : ℕ) : NormalOre sourceDerivation →+* LocalDivision K m := oreLift _ (c.localTarget m)

def genericMomentum (u h : positionField) : NormalOre sourceDerivation :=
  normalCoefficient _ (sourceDerivation u)⁻¹*(normalVariable _ + normalCoefficient _ h)

theorem global_momentum (u h : positionField) :
    CubicOreDescent.evaluate positionField genericDerivative source_stable (genericMomentum u h) = twistedMomentum u h := by
  unfold genericMomentum CubicOreDescent.evaluate
  rw [map_mul,map_add,oreLift_variable,oreLift_coefficient,oreLift_coefficient]
  rfl

theorem local_momentum (m : ℕ) (u h : positionField) :
    c.onOperators m (genericMomentum u h) =
      (c.onPositions m (sourceDerivation u))⁻¹*(changedDerivative m c.S c.T+c.onPositions m h) := by
  unfold genericMomentum onOperators
  rw [map_mul,map_add,oreLift_variable,oreLift_coefficient,oreLift_coefficient]
  change c.onPositions m ((sourceDerivation u)⁻¹)*_ = _
  rw [map_inv₀]; rfl

end SourceGerm
end
end CubicComponentBalance.Chart
