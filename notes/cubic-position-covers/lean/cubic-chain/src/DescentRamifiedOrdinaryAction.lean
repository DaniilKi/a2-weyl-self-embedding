import DescentRamifiedRowScalars

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre AlgebraicAnalysis OreDivision OreAssociativity CubicOreDescent
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

def ramifiedScalar (b : K) (e : ℕ) (he : e≠0) (m : ℕ) : RatFunc K →+* LocalDivision K m :=
  (meromorphicLocal m).comp (ramifiedExpansion b e he)

def ramifiedOrdinary (c : SourceGerm K) (u h : positionField) (b : K) (e : ℕ) (he : e≠0)
    (m : ℕ) (F : RatFunc K) : LocalDivision K m :=
  c.onOperators m (genericMomentum u h)-ramifiedScalar b e he m F

theorem ramified_position (c : SourceGerm K) (u : positionField) (b : K) (e : ℕ) (he : e≠0)
    (coord : meromorphicGerm c.onRegular c.onRegular_injective u=series K (PowerSeries.C b+PowerSeries.X^e))
    (m : ℕ) : ramifiedScalar b e he m RatFunc.X=c.onPositions m u := by
  change meromorphicLocal m (ramifiedExpansion b e he RatFunc.X)=_
  rw [ramifiedExpansion_X,←coord,meromorphicGerm_at]
  rfl

theorem ramified_constant (b a : K) (e : ℕ) (he : e≠0) (m : ℕ) :
    ramifiedScalar b e he m (RatFunc.C a)=seriesEmbedding m (PowerSeries.C a) := by
  change meromorphicLocal m (ramifiedExpansion b e he (RatFunc.C a))=_
  rw [ramifiedExpansion_C]; exact meromorphic_series m (PowerSeries.C a)

private theorem generic_unit (u h : positionField) (hn : positionDerivative u≠0) :
    genericMomentum u h*normalCoefficient sourceDerivation u-normalCoefficient sourceDerivation u*genericMomentum u h=1 := by
  let : CharZero Ambient := charZero_of_injective_ringHom (chartScalar.comp (MvPolynomial.C : ℚ →+* A)).injective
  apply evaluate_faithful positionField genericDerivative genericPosition source_stable derivative_position_relation
    (fun _ ha => positions_commute ha (regularPositions_le regularInverse))
  simpa only [map_sub,map_mul,map_one,global_momentum,globalEval_coeff] using
    twisted_unit_relation u.property h.property hn

/-- At any finite physical ramification index, the translated-back
derivative acts on every rational target coefficient by the ordinary rule. -/
theorem ramified_scalar_derivative (c : SourceGerm K) (u h : positionField) (hn : positionDerivative u≠0)
    (b : K) (e : ℕ) (he : e≠0) (coord : meromorphicGerm c.onRegular c.onRegular_injective u=
      series K (PowerSeries.C b+PowerSeries.X^e)) (m : ℕ) (F f : RatFunc K) :
    let s := ramifiedScalar b e he m
    let d := ramifiedOrdinary c u h b e he m F
    d*s f-s f*d=s (targetRationalDerivative f) := by
  intro s d
  apply derivative_from_coordinate
  · intro a
    have sc (v : positionField) : Commute (c.onPositions m v) (s (RatFunc.C a)) := by
      have H := (Commute.all (meromorphicGerm c.onRegular c.onRegular_injective v)
        (ramifiedExpansion b e he (RatFunc.C a))).map (meromorphicLocal m)
      rw [meromorphicGerm_at] at H; exact H
    have dc : Commute (changedDerivative m c.S c.T) (s (RatFunc.C a)) := by
      rw [show s (RatFunc.C a)=_ from ramified_constant b a e he m]
      exact ((Commute.all _ _).map (seriesEmbedding m)).mul_left (derivative_commute_constant m a)
    change Commute (c.onOperators m (genericMomentum u h)-s F) (s (RatFunc.C a))
    rw [c.local_momentum]
    exact ((sc _).inv_left₀.mul_left (dc.add_left (sc _))).sub_left ((Commute.all F (RatFunc.C a)).map s)
  · have ev := ramified_position c u b e he coord m
    have fixed : c.onOperators m (normalCoefficient sourceDerivation u)=c.onPositions m u := oreLift_coefficient ..
    have H := congrArg (c.onOperators m) (generic_unit u h hn)
    rw [map_sub,map_mul,map_mul,map_one,fixed,←ev] at H
    change (c.onOperators m (genericMomentum u h)-s F)*s RatFunc.X-
      s RatFunc.X*(c.onOperators m (genericMomentum u h)-s F)=1
    have comm := ((Commute.all F RatFunc.X).map s).eq
    rw [sub_mul,mul_sub,comm,←H]
    abel

#print axioms ramified_position
#print axioms ramified_constant
#print axioms ramified_scalar_derivative
end
end CubicDescentAssembly
