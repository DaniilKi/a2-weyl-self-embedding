import CubicTwistDichotomy
import CubicGlobalIrregularCost

namespace CubicComponentBalance.Chart.SourceGerm
open CubicScaledOre CubicRamification PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- At a monomial ramification point the rational twist itself determines
the alternative. In the pole branch the estimate is on the original
polynomial's top coefficient throughout the translation. -/
theorem global_twist_alternative (c : SourceGerm K) (e : ℕ) (prime : Nat.Prime e)
    (w : K) (root : IsPrimitiveRoot w e) (u h : positionField) (hn : positionDerivative u ≠ 0)
    (monomial : meromorphicGerm c.onRegular c.onRegular_injective u = uniformizer K^e) :
    ∃ τ ∈ expandedField K e prime.ne_zero,
      (∃ R : PowerSeries K, ∀ m : ℕ, c.onPositions m h = c.jacobian m *
        (seriesEmbedding m R + (e : LocalDivision K m)*localCoordinate K m^(e-1)*meromorphicLocal m τ)) ∨
      ∃ (m : ℕ) (B : PowerSeries K), m ≠ 0 ∧ ¬e ∣ m ∧ constantCoeff B ≠ 0 ∧
        ∀ (P : longitudinal), P ≠ 0 → embedChart P ∈ generatedOverParameter u (twistedMomentum u h) →
        ∃ (p : Polynomial (targetPositions u)) (f : PowerSeries K), p ≠ 0 ∧
          transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P) =
            ∑ i ∈ Finset.range (p.natDegree+1), c.onPositions m (Subfield.inclusion (targetPositions_le u.property) (p.coeff i))*
              (c.onOperators m (genericMomentum u h))^i ∧
          c.onPositions m (Subfield.inclusion (targetPositions_le u.property) p.leadingCoeff) =
            seriesEmbedding m (expand e prime.ne_zero f) ∧
          (e=2 → p.natDegree ≤ f.order.toNat) ∧ (e=3 → 10*p.natDegree ≤ 9*f.order.toNat) := by
  obtain ⟨τ,ht,reg | irr⟩ := c.twist_dichotomy e prime.ne_zero h
  · exact ⟨τ,ht,Or.inl reg⟩
  obtain ⟨m,B,hm,moving,pole,eqn⟩ := irr
  refine ⟨τ,ht,Or.inr ⟨m,B,hm,moving,pole,?_⟩⟩
  intro P hp target
  have mon : c.onPositions m u = localCoordinate K m^e := by
    have H := congrArg (meromorphicLocal m) monomial
    rw [meromorphicGerm_at,map_pow,uniformizer,meromorphic_series] at H
    exact H
  have mom := c.translated_pole_momentum m e prime.ne_zero u h hn mon B _ eqn
  rw [mom]
  exact c.global_translated_cost m e hm prime.ne_zero P hp u h hn target mon B pole _
    (meromorphic_target_scalar m e prime.ne_zero ht) mom w root prime moving

end
end CubicComponentBalance.Chart.SourceGerm
