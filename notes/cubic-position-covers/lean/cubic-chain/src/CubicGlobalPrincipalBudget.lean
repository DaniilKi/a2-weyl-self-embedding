import CubicFinitePreimage
import CubicInfinitePreimage
import CubicIntrinsicCost

namespace CubicComponentBalance.Chart.SourceGerm
open CubicRamification PowerSeries
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem nonzero_row (L : longitudinal) (nz : L ≠ 0) (u h : positionField)
    (row : Polynomial (targetPositions u))
    (rep : embedChart L = ∑ i ∈ Finset.range (row.natDegree+1), (row.coeff i : Ambient)*(twistedMomentum u h)^i) :
    row.leadingCoeff ≠ 0 := by
  apply Polynomial.leadingCoeff_ne_zero.mpr
  intro z
  subst row
  simp only [Polynomial.coeff_zero,Subfield.coe_zero,zero_mul,Finset.sum_const_zero] at rep
  exact nz ((map_eq_zero_iff _ embedChart_injective).mp rep)

/-- If every geometric target fibre has an interior preimage, the single
rational principal coefficient is polynomial of degree at most twice the
order. At every interior prime ramification point its numerator pays the
local cost, including the projective degree deficit at infinity. -/
theorem global_principal_budget {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h))
    (L : longitudinal) (nz : L ≠ 0) (row : Polynomial (targetPositions u))
    (rep : embedChart L = ∑ i ∈ Finset.range (row.natDegree+1), (row.coeff i : Ambient)*(twistedMomentum u h)^i)
    (target : embedChart L ∈ generatedOverParameter u (twistedMomentum u h)) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    ∀ deg : 0 < max v.num.natDegree v.denom.natDegree,
    (∀ b : K, ∃ a : K, a ≠ 0 ∧ D.eval a ≠ 0 ∧ N.eval a / D.eval a=b) →
    (∃ a : K, a ≠ 0 ∧ D.eval a=0) →
    ∃ F : RatFunc BaseLine, F ≠ 0 ∧
      placeTarget u (position_transcendental u deg) F = positionLineEquiv (Subfield.inclusion (targetPositions_le u.property) row.leadingCoeff) ∧
      F.denom.natDegree=0 ∧ F.num.natDegree ≤ 2*row.natDegree ∧
      ∀ (a : K), a ≠ 0 → ∀ (e : ℕ), Nat.Prime e →
        let b := N.eval a / D.eval a
        (D.eval a=0 → e=D.rootMultiplicity a) →
        (D.eval a≠0 → e=(N-Polynomial.C b*D).rootMultiplicity a) →
        ∃ k : ℕ, (D.eval a ≠ 0 → k=(F.num.map ι).rootMultiplicity b) ∧
          (D.eval a=0 → k+F.num.natDegree=2*row.natDegree) ∧
          (e=2 → row.natDegree ≤ k) ∧ (e=3 → 10*row.natDegree ≤ 9*k) := by
  intro v ι N D deg covered atInf
  let tr := position_transcendental u deg
  obtain ⟨F,top,_⟩ := target_function_exists_unique u tr row.leadingCoeff
  have fn : F ≠ 0 := by
    intro z
    rw [z,map_zero] at top
    have eqn := (map_eq_zero_iff _ positionLineEquiv.injective).mp top.symm
    exact nonzero_row L nz u h row rep ((map_eq_zero_iff _ (Subfield.inclusion (targetPositions_le u.property)).injective).mp eqn)
  have regular (b : K) : (F.denom.map ι).eval b ≠ 0 := by
    obtain ⟨a,ha,da,ba⟩ := covered b
    rw [← ba]
    exact denominator_at_finite_preimage hr ha u h hn L nz row rep tr F fn top da
  have den := CubicDescentBounds.denominator_degree_zero regular
  rw [Polynomial.natDegree_map_eq_of_injective ι.injective] at den
  obtain ⟨a,ha,da⟩ := atInf
  have bound := degree_at_infinite_preimage hr ha u h hn L nz row rep target tr F fn top da
  rw [den,zero_add] at bound
  refine ⟨F,fn,top,den,bound,?_⟩
  intro a ha e prime b ep ef
  obtain ⟨k,fin,inf,dbl,trp⟩ := intrinsic_point_cost hr ha u h hn P Q unit p q L nz row rep target tr F fn top deg e prime ep ef
  exact ⟨k,fun notPole => (fin notPole).2,fun pole => by simpa only [den,zero_add] using inf pole,dbl,trp⟩

end
end CubicComponentBalance.Chart.SourceGerm
