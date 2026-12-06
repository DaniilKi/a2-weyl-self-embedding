import CubicNormalizedGerm
import CubicRationalOperatorGerm
import CubicGermFaithfulness
import CubicPolynomialCost

namespace CubicComponentBalance.Chart.SourceGerm
open CubicScaledOre CubicOreDescent PowerSeries CubicRamification AlgebraicAnalysis OreAssociativity
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem monomial_coeff_mem {D R S : Type*} [DivisionRing D] [Ring R] [Ring S]
    (g : R →+* D) (f : S →+* R) (x : S) : g (f x) ∈ Subfield.closure (Set.range (g.comp f)) :=
  Subfield.subset_closure (Set.mem_range_self x)

omit [CharZero K] in
private theorem normal_parameter (m e : ℕ) (he : e ≠ 0) :
    localCoordinate K m^e ∈ targetScalars m e he := by
  have mem := monomial_coeff_mem (seriesEmbedding (K := K) m) ((expand e he : PowerSeries K →ₐ[K] PowerSeries K).toRingHom) (X : PowerSeries K)
  change seriesEmbedding m (expand e he (X : PowerSeries K)) ∈ targetScalars m e he at mem
  rw [expand_X,(seriesEmbedding m).map_pow] at mem
  exact mem

theorem normalized_regular_member (c : SourceGerm K) (m e : ℕ) (he : e ≠ 0) (P : longitudinal)
    (u h : positionField) (hn : positionDerivative u ≠ 0) (target : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (monomial : c.onPositions m u = localCoordinate K m^e) (B : PowerSeries K)
    (twist : c.onPositions m h = -(c.jacobian m*((localCoordinate K m^(m+1))⁻¹*seriesEmbedding m B)))
    (w : K) (root : w^e=1) :
    transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P) ∈ targetField m e w B := by
  have hu : c.onPositions m u ∈ targetScalars m e he := by rw [monomial]; exact normal_parameter m e he
  have incl : targetScalars (K := K) m e he ≤ targetField m e w B := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨f,rfl⟩
    exact target_series_mem m e he w root B f
  obtain ⟨p,eqn⟩ := c.realized_twisted_expression m P u h hn target
  rw [eqn,← c.local_momentum,c.normalized_momentum m e he u h hn monomial B twist]
  apply Subfield.sum_mem
  intro i _
  exact (targetField m e w B).mul_mem (incl (c.target_coefficients m e he u hu (p.coeff i)))
    ((targetField m e w B).pow_mem (Subfield.subset_closure (Set.mem_insert _ _)) _)


omit [CharZero K] in
private theorem constants_injective (m : ℕ) : Function.Injective ((seriesEmbedding m).comp (C (R := K))) :=
  (seriesEmbedding_injective m).comp C_injective

private instance localCharZero (m : ℕ) : CharZero (LocalDivision K m) :=
  charZero_of_injective_ringHom (constants_injective m)

theorem onOperators_injective (c : SourceGerm K) (m : ℕ) : Function.Injective (c.onOperators m) := by
  let t := positionInclusion regularParameter
  apply oreLift_injective _ _ (c.onPositions m t) (c.onPositions m).injective
  · change changedDerivative m c.S c.T*c.onPositions m t-c.onPositions m t*changedDerivative m c.S c.T=1
    rw [c.onPositions_derivative,show sourceDerivation t=1 from Subtype.ext derivative_position_relation,map_one]
  · intro a
    have comm : Commute a t := Subtype.ext (positions_commute a.property t.property).eq
    exact comm.map (c.onPositions m)

theorem transported_ne_zero (c : SourceGerm K) (m : ℕ) (P : longitudinal) (hp : P ≠ 0) :
    transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P) ≠ 0 := by
  rw [← c.onOperators_regular]
  intro hz
  have h := (map_eq_zero_iff _ (c.onOperators_injective m)).mp hz
  have eqn := extendChart_realizes P
  rw [h,map_zero] at eqn
  exact hp ((map_eq_zero_iff _ embedChart_injective).mp eqn.symm)

set_option maxHeartbeats 500000 in
/-- For a nonzero global chart operator in the rational target field, the
principal coefficient costs follow at a normalized irregular ramification
point. Both the source and the target finite expressions are derived here. -/
theorem global_irregular_cost (c : SourceGerm K) (m e : ℕ) (hm : m ≠ 0) (he : e ≠ 0)
    (P : longitudinal) (hp : P ≠ 0) (u h : positionField) (hn : positionDerivative u ≠ 0)
    (target : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (monomial : c.onPositions m u=localCoordinate K m^e)
    (B : PowerSeries K) (pole : constantCoeff B ≠ 0)
    (twist : c.onPositions m h = -(c.jacobian m*((localCoordinate K m^(m+1))⁻¹*seriesEmbedding m B)))
    (w : K) (root : IsPrimitiveRoot w e) (prime : Nat.Prime e) (moving : ¬ e ∣ m) :
    ∃ (p : Polynomial (targetPositions u)) (f : PowerSeries K), p ≠ 0 ∧
      transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P) =
        ∑ i ∈ Finset.range (p.natDegree+1), c.onPositions m (Subfield.inclusion (targetPositions_le u.property) (p.coeff i))*
          (targetDerivative m e B)^i ∧
      c.onPositions m (Subfield.inclusion (targetPositions_le u.property) p.leadingCoeff) = seriesEmbedding m (expand e he f) ∧
      (e=2 → p.natDegree ≤ f.order.toNat) ∧ (e=3 → 10*p.natDegree ≤ 9*f.order.toNat) := by
  let L := transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P)
  have nz : L ≠ 0 := c.transported_ne_zero m P hp
  obtain ⟨p,repr⟩ := c.realized_twisted_expression m P u h hn target
  rw [← c.local_momentum,c.normalized_momentum m e he u h hn monomial B twist] at repr
  let F := (c.onPositions m).comp (Subfield.inclusion (targetPositions_le u.property))
  have hu : c.onPositions m u ∈ targetScalars m e he := by rw [monomial]; exact normal_parameter m e he
  obtain ⟨pn,v,lead,dbl,trp⟩ := polynomial_cost m e hm he B pole w root prime moving L nz F
    (c.target_coefficients m e he u hu) (regular_at_ramification c.r c.a c.interior m c.S c.T c.ht c.st P) p repr
  exact ⟨p,v,pn,repr,lead,dbl,trp⟩

set_option maxHeartbeats 500000 in
theorem global_translated_cost (c : SourceGerm K) (m e : ℕ) (hm : m ≠ 0) (he : e ≠ 0)
    (P : longitudinal) (hp : P ≠ 0) (u h : positionField) (hn : positionDerivative u ≠ 0)
    (target : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (monomial : c.onPositions m u=localCoordinate K m^e)
    (B : PowerSeries K) (pole : constantCoeff B ≠ 0)
    (τ : LocalDivision K m) (scalar : τ ∈ targetScalars m e he)
    (twist : c.onOperators m (genericMomentum u h) = targetDerivative m e B + τ)
    (w : K) (root : IsPrimitiveRoot w e) (prime : Nat.Prime e) (moving : ¬ e ∣ m) :
    ∃ (p : Polynomial (targetPositions u)) (f : PowerSeries K), p ≠ 0 ∧
      transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P) =
        ∑ i ∈ Finset.range (p.natDegree+1), c.onPositions m (Subfield.inclusion (targetPositions_le u.property) (p.coeff i))*
          (targetDerivative m e B + τ)^i ∧
      c.onPositions m (Subfield.inclusion (targetPositions_le u.property) p.leadingCoeff) = seriesEmbedding m (expand e he f) ∧
      (e=2 → p.natDegree ≤ f.order.toNat) ∧ (e=3 → 10*p.natDegree ≤ 9*f.order.toNat) := by
  let L := transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P)
  have nz : L ≠ 0 := c.transported_ne_zero m P hp
  obtain ⟨p,repr⟩ := c.realized_twisted_expression m P u h hn target
  rw [← c.local_momentum,twist] at repr
  let F := (c.onPositions m).comp (Subfield.inclusion (targetPositions_le u.property))
  have hu : c.onPositions m u ∈ targetScalars m e he := by rw [monomial]; exact normal_parameter m e he
  obtain ⟨member,unitW⟩ := translated_momentum m e he w root.pow_eq_one B τ scalar
  obtain ⟨pn,v,lead,dbl,trp⟩ := polynomial_shifted_cost m e hm he B pole w root prime moving _ member unitW L nz F
    (c.target_coefficients m e he u hu) (regular_at_ramification c.r c.a c.interior m c.S c.T c.ht c.st P) p repr
  exact ⟨p,v,pn,repr,lead,dbl,trp⟩


end
end CubicComponentBalance.Chart.SourceGerm


