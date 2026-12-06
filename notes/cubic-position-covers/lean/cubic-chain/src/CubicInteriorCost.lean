import CubicReciprocalCost
import CubicGeometricScale
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace CubicComponentBalance.Chart.SourceGerm
open PowerSeries CubicRamification CubicScaledOre
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem meromorphic_lead (c : SourceGerm K) (m e : ℕ) (he : e ≠ 0)
    (v : positionField) (f : PowerSeries K)
    (eqn : c.onPositions m v = seriesEmbedding m (expand e he f)) :
    meromorphicGerm c.onRegular c.onRegular_injective v = series K (expand e he f) := by
  apply (meromorphicLocal (K := K) m).injective
  rw [meromorphicGerm_at,meromorphic_series]
  exact eqn

/-- At every prime-ramified interior point of the geometric source line, the
fixed global principal tensor has the double/triple zero cost. The reciprocal
Jacobian is included for points over infinity. -/
theorem interior_principal_cost {r a : K} (hr : Transcendental ℚ r) (ha : a ≠ 0)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h))
    (L : longitudinal) (nz : L ≠ 0) (row : Polynomial (targetPositions u))
    (rep : embedChart L = ∑ i ∈ Finset.range (row.natDegree+1), (row.coeff i : Ambient)*(twistedMomentum u h)^i)
    (target : embedChart L ∈ generatedOverParameter u (twistedMomentum u h)) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    let b := N.eval a / D.eval a
    let top := Subfield.inclusion (targetPositions_le u.property) row.leadingCoeff
    0 < max v.num.natDegree v.denom.natDegree →
    ∀ (e : ℕ) (prime : Nat.Prime e),
    (D.eval a=0 → e=D.rootMultiplicity a) →
    (D.eval a≠0 → e=(N-Polynomial.C b*D).rootMultiplicity a) →
    ∃ (c : SourceGerm K) (f : PowerSeries K), c.r=r ∧ c.a=a ∧
      ((D.eval a ≠ 0 ∧ meromorphicGerm c.onRegular c.onRegular_injective u = series K (C b+X^e) ∧
          meromorphicGerm c.onRegular c.onRegular_injective top = series K (expand e prime.ne_zero f)) ∨
       (D.eval a = 0 ∧ (meromorphicGerm c.onRegular c.onRegular_injective u)⁻¹ = uniformizer K^e ∧
          meromorphicGerm c.onRegular c.onRegular_injective (top * (-(u⁻¹^2))^row.natDegree) = series K (expand e prime.ne_zero f))) ∧
      (e=2 → row.natDegree ≤ f.order.toNat) ∧ (e=3 → 10*row.natDegree ≤ 9*f.order.toNat) := by
  intro v N D b top deg e prime ep ef
  let : NeZero (e : K) := ⟨by exact_mod_cast prime.ne_zero⟩
  obtain ⟨w,root⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K e
  obtain ⟨s,k,sr,sa,nk,chart⟩ := position_chart_at_point hr ha u deg
  obtain ⟨c,φ,cr,ca,ev,constant,power⟩ := s.absorb_point_scale e prime.ne_zero k nk
  rcases chart with ⟨finite,H⟩ | ⟨pole,H⟩
  · rw [← ef finite] at H
    have mon : meromorphicGerm c.onRegular c.onRegular_injective u = series K (C b+X^e) := by
      rw [ev,H,(series K).map_add,φ.map_add,constant,power,(series K).map_add,(series K).map_pow]
    obtain ⟨m,f,_,_,lead,dbl,trp⟩ := c.translated_unit_pair_cost e prime w root u h hn b mon P Q unit p q L nz row rep
    exact ⟨c,f,cr.trans sr,ca.trans sa,Or.inl ⟨finite,mon,c.meromorphic_lead m e prime.ne_zero top f lead⟩,dbl,trp⟩
  · rw [← ep pole] at H
    have mon : (meromorphicGerm c.onRegular c.onRegular_injective u)⁻¹=uniformizer K^e := by
      rw [ev,← map_inv₀,H,power]
    have nu : u.val ≠ 0 := by intro z; apply hn; simp [z,positionDerivative]
    obtain ⟨m,f,_,_,lead,dbl,trp⟩ := c.reciprocal_unit_pair_cost e prime w root u h nu hn mon P Q unit p q L nz row rep target
    exact ⟨c,f,cr.trans sr,ca.trans sa,Or.inr ⟨pole,mon,c.meromorphic_lead m e prime.ne_zero _ f lead⟩,dbl,trp⟩

end
end CubicComponentBalance.Chart.SourceGerm

