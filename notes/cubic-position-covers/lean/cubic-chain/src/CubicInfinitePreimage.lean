import CubicReciprocalCost
import CubicGeometricScale
import CubicPointRegularity
import CubicTargetInfinity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace CubicComponentBalance.Chart.SourceGerm
open CubicScaledOre CubicRamification PowerSeries
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem regular_target_pullback (c : SourceGerm K) (e : ℕ) (he : e ≠ 0) (v : positionField)
    (mon : meromorphicGerm c.onRegular c.onRegular_injective v = series K (X^e)) (b : targetPositions v)
    (G : PowerSeries K) (regular : meromorphicGerm c.onRegular c.onRegular_injective
        (Subfield.inclusion (targetPositions_le v.property) b) = series K G) :
    ∃ f : PowerSeries K, meromorphicGerm c.onRegular c.onRegular_injective
        (Subfield.inclusion (targetPositions_le v.property) b) = series K (expand e he f) := by
  let : NeZero (e : K) := ⟨by exact_mod_cast he⟩
  obtain ⟨w,root⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K e
  have hu := c.translated_scalar 0 e he v 0 (by simpa only [map_zero,zero_add] using mon)
  have mem := c.target_coefficients 0 e he v hu b
  have loc := congrArg (meromorphicLocal 0) regular
  rw [meromorphicGerm_at,meromorphic_series] at loc
  change c.onPositions 0 _ = _ at loc
  obtain ⟨f,H⟩ := regular_target_series 0 e he w root G (loc ▸ mem)
  exact ⟨f,by rw [H,regular]⟩

/-- One interior preimage over infinity gives the global upper bound on the
degree of the rational principal coefficient, also at a simple pole of u. -/
theorem degree_at_infinite_preimage {r a : K} (hr : Transcendental ℚ r) (ha : a ≠ 0)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (L : longitudinal) (nz : L ≠ 0) (row : Polynomial (targetPositions u))
    (rep : embedChart L = ∑ i ∈ Finset.range (row.natDegree+1), (row.coeff i : Ambient)*(twistedMomentum u h)^i)
    (target : embedChart L ∈ generatedOverParameter u (twistedMomentum u h))
    (tr : Transcendental BaseLine (positionLineEquiv u)) (F : RatFunc BaseLine) (fn : F ≠ 0)
    (top : placeTarget u tr F = positionLineEquiv (Subfield.inclusion (targetPositions_le u.property) row.leadingCoeff))
    (pole : ((positionLineEquiv u).denom.map (baseValue r hr)).eval a = 0) :
    F.num.natDegree ≤ F.denom.natDegree+2*row.natDegree := by
  let D := (positionLineEquiv u).denom.map (baseValue r hr)
  let e := D.rootMultiplicity a
  have dn : D ≠ 0 := (Polynomial.map_ne_zero_iff (baseValue r hr).injective).mpr (positionLineEquiv u).denom_ne_zero
  have he : e ≠ 0 := Nat.ne_of_gt ((Polynomial.rootMultiplicity_pos dn).mpr pole)
  obtain ⟨s,k,_,_,nk,H⟩ := pole_position_chart hr ha u pole
  obtain ⟨c,φ,_,_,ev,_,power⟩ := s.absorb_point_scale e he k nk
  have mon : (meromorphicGerm c.onRegular c.onRegular_injective u)⁻¹ = uniformizer K^e := by
    rw [ev,← map_inv₀,H,power]
  have shape : meromorphicGerm c.onRegular c.onRegular_injective u⁻¹ = series K (X^e) := by rw [map_inv₀,mon,map_pow]
  have nu : u.val ≠ 0 := by intro z; apply hn; simp [z,positionDerivative]
  obtain ⟨p,row',_,coef⟩ := reciprocal_row L nz u h nu hn row rep target
  obtain ⟨G,reg⟩ := c.regular_leading_at_finite_position u⁻¹ h (reciprocal_derivative_ne nu hn) _ shape L nz p row'
  obtain ⟨f,eqn⟩ := c.regular_target_pullback e he u⁻¹ shape p.leadingCoeff G reg
  rw [← coef] at eqn
  have order := c.target_infinity_order u tr row.leadingCoeff F fn top e he row.natDegree f mon eqn
  omega

end
end CubicComponentBalance.Chart.SourceGerm
