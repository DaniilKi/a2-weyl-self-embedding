import DescentAffineDivisionEquality
import DescentFixedAffineFractions

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open AlgebraicAnalysis AlgebraicAnalysis.Weyl OreDivision OreAssociativity CubicRamification CubicScaledOre
noncomputable section
attribute [-instance] positionFieldComm

/-- In the original cubic problem the candidate affine Weyl pair generates
the entire ordinary target division algebra over the geometric constants.
The base chart, degree and both original inverse words are retained. -/
theorem geometric_cubic_birational_model (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (eqn : generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q)) :
    let K := AlgebraicClosure BaseLine
    let r := algebraMap BaseLine K RatFunc.X
    ∃ (b : Option BaseLine) (p q : Polynomial (Polynomial K)) (F : RatFunc K)
      (θ : Polynomial (WeylAlg ℚ 1) →+* LocalDivision K 0),
      let z := missingTargetChart u b
      generatedOverParameter z (twistedMomentum z h)=generatedOverParameter (embedChart P) (embedChart Q) ∧
      max (positionLineEquiv z).num.natDegree (positionLineEquiv z).denom.natDegree=3 ∧
      θ X=seriesEmbedding 0 (PowerSeries.C r) ∧
      θ (C (generator ℚ 1 (.inl 0)))=affineRowAt 0 p ∧ θ (C (generator ℚ 1 (.inr 0)))=affineRowAt 0 q ∧
      wordRightFraction θ (localCoordinate K 0) ∧ wordRightFraction θ (localDerivative K 0+finiteScalar 0 0 F) ∧
      (let act (o : Polynomial (Polynomial K)) := o.eval₂ (rationalMultiplication.comp targetPolynomial) rationalDerivation.toLinearMap
       act q*act p-act p*act q=1) ∧
      affineDivision (affineRowAt 0 p) (affineRowAt 0 q)=affineDivision (localCoordinate K 0) (localDerivative K 0) := by
  intro K r
  let g := algebraMap BaseLine K
  let f := (aeval (R := ℚ) r).toRingHom
  let j := g.comp (algebraMap (Polynomial ℚ) BaseLine)
  have maps : f=j := by
    apply Polynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (Subsingleton.elim (f.comp C) (j.comp C)) a
    · simp [f,j,g,r,RatFunc.algebraMap_X]
  have hr : Transcendental ℚ r := by
    apply transcendental_iff_injective.mpr
    change Function.Injective f
    rw [maps]
    exact g.injective.comp (RatFunc.algebraMap_injective ℚ)
  have positive : 0 < max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree := by omega
  obtain ⟨b,_,sheets⟩ := regenerative_unique_exceptional_chart hr u h P Q unit degree eqn
  let z := missingTargetChart u b
  have ez := (missing_target_field u h (regenerative_derivative_ne u h P Q unit eqn) b).trans eqn
  obtain ⟨dz,simple⟩ := normalized_target_simple_data hr u b positive sheets
  obtain ⟨p,q,F,θ,par,px,qx,br,fx,fd⟩ := affine_pair_inverse_words hr z h P Q unit ez (dz.symm ▸ positive) simple
  exact ⟨b,p,q,F,θ,ez,dz.trans degree,par,px,qx,fx,fd,br,affine_inverse_words_generate r p q F θ par px qx fx fd⟩

#print axioms geometric_cubic_birational_model
end
end CubicDescentAssembly
