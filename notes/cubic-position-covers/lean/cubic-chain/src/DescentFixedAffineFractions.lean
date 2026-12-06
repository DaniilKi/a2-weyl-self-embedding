import DescentAffineReductionBatch
import DescentOriginalInverseFractions

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicPrincipalCoefficient AlgebraicAnalysis AlgebraicAnalysis.Weyl OreDivision OreAssociativity CubicRamification CubicScaledOre
noncomputable section
attribute [-instance] positionFieldComm

/-- The same polynomial Weyl representation evaluates both cleared inverse
fractions in the physical germ where the new target has no regular mate. -/
def clearedAtGerm {K : Type*} [Field K] [CharZero K] (c : SourceGerm K)
    (χ : WeylAlg ℚ 1 →ₐ[ℚ] longitudinal) (L : NormalOre sourceDerivation) : Prop :=
  ∃ n d : Polynomial (WeylAlg ℚ 1), c.onOperators 0 (chartSource (polynomialMap χ d))≠0 ∧
    c.onOperators 0 L*c.onOperators 0 (chartSource (polynomialMap χ d))=
      c.onOperators 0 (chartSource (polynomialMap χ n))

/-- The original cubic over ℚ(r) needs no auxiliary choice of coefficient
field or transcendental specialization. The affine row models, original
inverse fractions and ramified obstruction use one changed target. -/
theorem geometric_cubic_affine_fractions (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (eqn : generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q)) :
    let K := AlgebraicClosure BaseLine
    ∃ (b : Option BaseLine) (c : SourceGerm K) (φ : K → longitudinal →+* LocalDivision K 0)
      (p q : Polynomial (Polynomial K)) (χ : WeylAlg ℚ 1 →ₐ[ℚ] longitudinal),
      let z := missingTargetChart u b
      generatedOverParameter z (twistedMomentum z h)=generatedOverParameter (embedChart P) (embedChart Q) ∧
      (∀ t : K, φ t P=p.eval₂ ((finiteScalar t 0).comp targetPolynomial) (localDerivative K 0) ∧
        φ t Q=q.eval₂ ((finiteScalar t 0).comp targetPolynomial) (localDerivative K 0)) ∧
      (let action (o : Polynomial (Polynomial K)) := o.eval₂ (rationalMultiplication.comp targetPolynomial) rationalDerivation.toLinearMap
       action q*action p-action p*action q=1) ∧
      c.r=algebraMap BaseLine K RatFunc.X ∧
      (∀ (f : ℕ → PowerSeries K) (j : ℕ), bracket (c.onPositions 0 z) (localOperator 0 f j)≠1) ∧
      χ (generator ℚ 1 (.inl 0))=P ∧ χ (generator ℚ 1 (.inr 0))=Q ∧
      hasSourceFraction χ (normalCoefficient sourceDerivation z) ∧ hasSourceFraction χ (genericMomentum z h) ∧
      clearedAtGerm c χ (normalCoefficient sourceDerivation z) ∧ clearedAtGerm c χ (genericMomentum z h) := by
  intro K
  let g := algebraMap BaseLine K
  let f := (aeval (R := ℚ) (g RatFunc.X)).toRingHom
  let j := g.comp (algebraMap (Polynomial ℚ) BaseLine)
  have maps : f=j := by
    apply Polynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (Subsingleton.elim (f.comp C) (j.comp C)) a
    · simp [f,j,RatFunc.algebraMap_X]
  have hr : Transcendental ℚ (g RatFunc.X) := by
    apply transcendental_iff_injective.mpr
    change Function.Injective f
    rw [maps]
    exact g.injective.comp (RatFunc.algebraMap_injective ℚ)
  obtain ⟨b,c,φ,p,q,eqz,rows,comm,cr,mate⟩ := regenerative_cubic_affine_reduction hr u h P Q unit degree eqn
  obtain ⟨χ,hp,hq,zfrac,dfrac⟩ := original_inverse_right_fractions (missingTargetChart u b) h P Q unit eqz
  exact ⟨b,c,φ,p,q,χ,eqz,rows,comm,cr,mate,hp,hq,zfrac,dfrac,
    source_fraction_at_germ c 0 χ _ zfrac,source_fraction_at_germ c 0 χ _ dfrac⟩

#print axioms geometric_cubic_affine_fractions
end
end CubicDescentAssembly
