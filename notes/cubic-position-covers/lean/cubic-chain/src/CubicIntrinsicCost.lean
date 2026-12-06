import CubicInteriorCost
import CubicTargetNumerator
import CubicTargetInfinity
import CubicTensorBudget

namespace CubicComponentBalance.Chart.SourceGerm
open PowerSeries CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Intrinsic multiplicities of the single rational target principal tensor,
at any interior point of prime ramification index on the embedded source. -/
theorem intrinsic_point_cost {r a : K} (hr : Transcendental ℚ r) (ha : a ≠ 0)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h))
    (L : longitudinal) (nz : L ≠ 0) (row : Polynomial (targetPositions u))
    (rep : embedChart L = ∑ i ∈ Finset.range (row.natDegree+1), (row.coeff i : Ambient)*(twistedMomentum u h)^i)
    (target : embedChart L ∈ generatedOverParameter u (twistedMomentum u h))
    (tr : Transcendental BaseLine (positionLineEquiv u)) (F : RatFunc BaseLine) (fn : F ≠ 0)
    (top : placeTarget u tr F = positionLineEquiv (Subfield.inclusion (targetPositions_le u.property) row.leadingCoeff)) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    let b := N.eval a / D.eval a
    0 < max v.num.natDegree v.denom.natDegree →
    ∀ (e : ℕ) (prime : Nat.Prime e),
    (D.eval a=0 → e=D.rootMultiplicity a) →
    (D.eval a≠0 → e=(N-Polynomial.C b*D).rootMultiplicity a) →
    ∃ k : ℕ, (D.eval a≠0 → (F.denom.map ι).eval b ≠ 0 ∧ k=(F.num.map ι).rootMultiplicity b) ∧
      (D.eval a=0 → k+F.num.natDegree=F.denom.natDegree+2*row.natDegree) ∧
      (e=2 → row.natDegree ≤ k) ∧ (e=3 → 10*row.natDegree ≤ 9*k) := by
  intro v ι N D b deg e prime ep ef
  obtain ⟨c,f,cr,_,A,dbl,trp⟩ := interior_principal_cost hr ha u h hn P Q unit p q L nz row rep target deg e prime ep ef
  refine ⟨f.order.toNat,?_,?_,dbl,trp⟩
  · intro finite
    rcases A with ⟨_,mon,lead⟩ | ⟨pole,_,_⟩
    · subst r
      exact c.target_numerator_order u tr row.leadingCoeff F fn top e prime.ne_zero b f mon lead
    · exact False.elim (finite pole)
  · intro pole
    rcases A with ⟨finite,_,_⟩ | ⟨_,mon,lead⟩
    · exact False.elim (finite pole)
    · exact c.target_infinity_order u tr row.leadingCoeff F fn top e prime.ne_zero row.natDegree f mon lead

end
end CubicComponentBalance.Chart.SourceGerm
