import DescentAffineWordFractions
import CubicFiniteMultiplicity

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

/-- The rational target scalar in the normalized finite source coordinate z=b+s^e. -/
def ramifiedExpansion (b : K) (e : ℕ) (he : e≠0) : RatFunc K →+* Meromorphic K :=
  IsFractionRing.lift (g := (expandedGerm e he).comp (polynomialAt b))
    ((expandedGerm_injective e he).comp ((Polynomial.coe_injective K).comp (Polynomial.taylorEquiv b).injective))

theorem ramifiedExpansion_poly (b : K) (e : ℕ) (he : e≠0) (p : Polynomial K) :
    ramifiedExpansion b e he (targetPolynomial p)=expandedGerm e he (polynomialAt b p) :=
  IsFractionRing.lift_algebraMap _ p

theorem ramifiedExpansion_one (b : K) : ramifiedExpansion b 1 one_ne_zero=finiteExpansion b := by
  apply IsFractionRing.ringHom_ext (A:=Polynomial K)
  intro p
  rw [←show targetPolynomial p=algebraMap (Polynomial K) (RatFunc K) p from rfl,ramifiedExpansion_poly,finiteExpansion_poly]
  change series K (PowerSeries.expand 1 one_ne_zero (polynomialAt b p))=_
  rw [PowerSeries.expand_one_apply]

theorem ramifiedExpansion_C (b a : K) (e : ℕ) (he : e≠0) :
    ramifiedExpansion b e he (RatFunc.C a)=germConst K a := by
  rw [←RatFunc.algebraMap_C,ramifiedExpansion_poly]
  change series K (PowerSeries.expand e he ((Polynomial.taylor b (Polynomial.C a) : Polynomial K) : PowerSeries K))=_
  rw [Polynomial.taylor_C,Polynomial.coe_C,PowerSeries.expand_C]; rfl

theorem ramifiedExpansion_X (b : K) (e : ℕ) (he : e≠0) :
    ramifiedExpansion b e he RatFunc.X=series K (PowerSeries.C b+PowerSeries.X^e) := by
  rw [←RatFunc.algebraMap_X,ramifiedExpansion_poly]
  change series K (PowerSeries.expand e he ((Polynomial.taylor b Polynomial.X : Polynomial K) : PowerSeries K))=_
  rw [Polynomial.taylor_X,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,map_add,
    PowerSeries.expand_X,PowerSeries.expand_C,add_comm]

/-- All normalized ramification indices use the same rational coefficient;
this identifies every original row on simple and ramified physical sheets. -/
theorem coefficient_on_all_finite_sheets {r : K} (hr : Transcendental ℚ r) (u : positionField)
    (tr : Transcendental BaseLine (positionLineEquiv u)) (x : targetPositions u) :
    ∃ G : RatFunc K, ∀ (c : SourceGerm K) (b : K) (e : ℕ) (he : e≠0), c.r=r →
      meromorphicGerm c.onRegular c.onRegular_injective u=series K (PowerSeries.C b+PowerSeries.X^e) →
      ∀ m : ℕ, c.onPositions m (Subfield.inclusion (targetPositions_le u.property) x)=
        meromorphicLocal m (ramifiedExpansion b e he G) := by
  obtain ⟨F,rep,_⟩ := target_function_exists_unique u tr x
  let ι := baseValue r hr
  refine ⟨targetPolynomial (F.num.map ι)/targetPolynomial (F.denom.map ι),?_⟩
  intro c b e he cr coord m
  subst r
  have H := c.target_function_germ u tr x F rep
  dsimp only at H
  rw [coord] at H
  rw [map_div₀,ramifiedExpansion_poly,ramifiedExpansion_poly]
  change c.onPositions m _=meromorphicLocal m (expandedGerm e he (germ b (F.num.map ι))/
    expandedGerm e he (germ b (F.denom.map ι)))
  rw [←finite_target_polynomial,←finite_target_polynomial,←H,meromorphicGerm_at]
  rfl

#print axioms ramifiedExpansion_poly
#print axioms ramifiedExpansion_one
#print axioms ramifiedExpansion_C
#print axioms ramifiedExpansion_X
#print axioms coefficient_on_all_finite_sheets
end
end CubicDescentAssembly
