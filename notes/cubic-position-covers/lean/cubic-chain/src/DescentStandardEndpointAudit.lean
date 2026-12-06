import DescentStandardBirationalReduction
import DescentCubicBoundaryAudit

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart AlgebraicAnalysis AlgebraicAnalysis.Weyl
noncomputable section
attribute [-instance] positionFieldComm

/-- Unconditional implication from regeneration of the original cubic to
a birational nonsurjective endomorphism of the standard rank-one Weyl
algebra over the algebraic closure of the actual parameter field. -/
theorem original_cubic_forces_standard_countermodel (u h : positionField) (P Q : longitudinal)
    (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (regenerates : generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q)) :
    let K := AlgebraicClosure BaseLine
    ∃ φ : WeylAlg K 1 →ₐ[K] WeylAlg K 1, Function.Injective φ ∧ weylBirational φ ∧ ¬Function.Surjective φ := by
  classical
  intro K
  by_contra none
  apply (original_cubic_no_regeneration_of_standard_birational _ u h P Q unit degree) regenerates
  intro k φ bir
  by_contra ns
  letI := Simplicity.isSimpleRing_weylAlg k 1
  exact none ⟨φ,φ.toRingHom.injective,bir,ns⟩

#print axioms weylBirational_iff_division_image
#print axioms original_cubic_no_regeneration_of_standard_birational
#print axioms original_cubic_forces_standard_countermodel
end
end CubicDescentAssembly
