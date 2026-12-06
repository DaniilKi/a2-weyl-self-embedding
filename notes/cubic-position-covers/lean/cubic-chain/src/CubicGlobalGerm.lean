import CubicGermDerivative
import CubicRegularNormal
import CubicOperatorCoordinate

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis OreDivision OreAssociativity PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem coefficientDerivation_chart (b : A) : coefficientDerivation (chartToRegular b) = chartToRegular (chartFlow b) :=
  Subtype.ext (derivative_on_chart b)

theorem regularGerm_derivative (r a : K) (ha : a ≠ 0) (z : regularPositions) :
    derivative (regularGerm r a ha z) = regularGerm r a ha (coefficientDerivation z) := by
  let g := regularGerm r a ha
  let defect (v : regularPositions) := derivative (g v) - g (coefficientDerivation v)
  have scalar (b : A) : defect (chartToRegular b) = 0 := by
    unfold defect g
    rw [coefficientDerivation_chart,regularGerm_chart,regularGerm_chart,chartGerm_flow r a ha b,sub_self]
  have product (u v : regularPositions) : defect (u*v) = defect u*g v + g u*defect v := by
    unfold defect
    rw [g.map_mul,Derivation.leibniz,coefficientDerivation.leibniz,g.map_add,g.map_mul,g.map_mul]
    simp only [smul_eq_mul]; ring
  obtain ⟨w,rfl⟩ := fromAway_bijective.2 z
  obtain ⟨n,b,e⟩ := IsLocalization.Away.surj x w
  have eqn := congrArg fromAway e
  rw [map_mul,← map_pow,fromAway_chart,fromAway_chart] at eqn
  have d := congrArg defect eqn
  rw [product,scalar,scalar,mul_zero,add_zero] at d
  have unit : IsUnit (g (chartToRegular (x^n))) := by
    rw [map_pow,map_pow]; exact (regular_x_unit.map g).pow n
  exact sub_eq_zero.mp (unit.mul_right_cancel (d.trans (zero_mul _).symm))

def germTarget (r a : K) (ha : a ≠ 0) :
    OreAmbient regularPositions (NormalOre (CubicRamification.regularDerivative K)) coefficientDerivation where
  embed := (normalCoefficient _).comp (regularGerm r a ha)
  x := normalVariable _
  relation b := by
    change normalVariable _ * normalCoefficient _ (regularGerm r a ha b) = _ + normalCoefficient _ _
    rw [normalVariable_mul_coefficient]
    congr 2
    exact regularGerm_derivative r a ha b

/-- Expand the actual global polynomial chart operators at any finite nonzero
point of the generic source coordinate. -/
def operatorGerm (r a : K) (ha : a ≠ 0) : longitudinal →+* NormalOre (CubicRamification.regularDerivative K) :=
  (oreLift _ (germTarget r a ha)).comp chartNormal

theorem operatorGerm_unit (r a : K) (ha : a ≠ 0) (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    operatorGerm r a ha Q*operatorGerm r a ha P-operatorGerm r a ha P*operatorGerm r a ha Q=1 := by
  let φ := operatorGerm r a ha
  change φ Q*φ P-φ P*φ Q=1
  apply sub_eq_iff_eq_add.mpr
  simpa only [φ.map_add,φ.map_mul,φ.map_one] using congrArg φ (sub_eq_iff_eq_add.mp unit)

theorem regular_at_ramification (r a : K) (ha : a ≠ 0) (m : ℕ) (S T : PowerSeries K)
    (ht : HasSubst T) (inv : S.subst T = X) (P : longitudinal) :
    ∃ (b : ℕ → PowerSeries K) (j : ℕ), CubicRamification.transportRegular m S T ht inv (operatorGerm r a ha P) =
      CubicScaledOre.localOperator m b j :=
  CubicRamification.transported_regular_expression .. 

end
end CubicComponentBalance.Chart


