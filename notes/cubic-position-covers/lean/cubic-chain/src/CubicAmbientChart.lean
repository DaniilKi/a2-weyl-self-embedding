import CubicDivisionBalance
import AlgebraicAnalysis.DifferentialOperators.PolynomialOperators
import AlgebraicAnalysis.Weyl.Domain
import Mathlib.RingTheory.OreLocalization.Ring

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis AlgebraicAnalysis.Weyl DifferentialOperators
open OreLocalization MulOpposite nonZeroDivisors
noncomputable section

abbrev AmbientWeyl := WeylAlg ℚ 2
private noncomputable instance ambientOre : OreSet (AmbientWeylᵐᵒᵖ)⁰ := by
  let := BernsteinSymbol.isNoetherian_right ℚ 2
  exact OreRightIntersection.oreSetOppositeOfIsNoetherian

/-- Rational differential operators in the two original chart variables. -/
def Ambient := (OreLocalization (AmbientWeylᵐᵒᵖ)⁰ AmbientWeylᵐᵒᵖ)ᵐᵒᵖ
noncomputable instance : DivisionRing Ambient :=
  inferInstanceAs (DivisionRing (OreLocalization (AmbientWeylᵐᵒᵖ)⁰ AmbientWeylᵐᵒᵖ)ᵐᵒᵖ)
private abbrev numerator : AmbientWeylᵐᵒᵖ →+* OreLocalization (AmbientWeylᵐᵒᵖ)⁰ AmbientWeylᵐᵒᵖ :=
  numeratorRingHom

def embedWeyl : AmbientWeyl →+* Ambient :=
  numerator.op.comp (RingEquiv.opOp AmbientWeyl).toRingHom

/-- Embed global longitudinal operators by identifying the polynomial
differential operators with the rational-coefficient second Weyl algebra. -/
def embedChart : longitudinal →+* Ambient :=
  embedWeyl.comp ((PolynomialOperators.weylEquiv ℚ 2).symm.toRingHom.comp
    (Subalgebra.inclusion (show longitudinal ≤ DifferentialOperators.algebra from inf_le_left)).toRingHom)

theorem embedChart_injective : Function.Injective embedChart := by
  let := Simplicity.isSimpleRing_weylAlg ℚ 2
  exact embedWeyl.injective.comp ((PolynomialOperators.weylEquiv ℚ 2).symm.injective.comp
    (Subalgebra.inclusion_injective _))

theorem regular_pair_excludes_position_power (φ : WeylAlg ℚ 1 →ₐ[ℚ] longitudinal) (d : ℕ) :
    embedChart (coefficient x)^(d+1) ∉
    Subfield.closure (Set.range (embedChart.comp (polynomialMap φ))) :=
  position_power_outside_division_closure embedChart embedChart_injective φ d

/-- Generation over ℚ(r) is division closure after adjoining r: any division
subring of this ambient ring already contains the rational prime field. -/
def generatedOverParameter (U V : Ambient) : Subfield Ambient :=
  Subfield.closure {embedChart (coefficient (x*y)), U, V}

private theorem pair_representation {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B]
    (P Q : B) (br : Q*P-P*Q = 1) :
    ∃ φ : WeylAlg ℚ 1 →ₐ[ℚ] B, φ (generator ℚ 1 (.inl 0)) = P ∧
      φ (generator ℚ 1 (.inr 0)) = Q := by
  obtain ⟨φ, _, hp, hq⟩ := residue_pair_faithful ℚ (B := B) (AlgHom.id ℚ B) P Q br
  exact ⟨φ,hp,hq⟩

theorem no_position_power_in_regular_pair (P Q : longitudinal) (br : Q*P-P*Q = 1) (d : ℕ) :
    embedChart (coefficient x)^(d+1) ∉ generatedOverParameter (embedChart P) (embedChart Q) := by
  obtain ⟨φ, hP, hQ⟩ := pair_representation P Q br
  apply fun h => regular_pair_excludes_position_power φ d (Subfield.closure_mono ?_ h)
  rintro a (rfl | rfl | rfl)
  · exact ⟨Polynomial.X, congrArg embedChart (Polynomial.eval₂_X ..)⟩
  · exact ⟨Polynomial.C (generator ℚ 1 (.inl 0)), congrArg embedChart
      ((Polynomial.eval₂_C ..).trans hP)⟩
  · exact ⟨Polynomial.C (generator ℚ 1 (.inr 0)), congrArg embedChart
      ((Polynomial.eval₂_C ..).trans hQ)⟩

/-- The cubic position t³ = (1/x)³ cannot have globally regular Weyl generators,
for any choice of its second generator, including rational scalar twists. -/
theorem cube_position_no_regeneration (V : Ambient) (P Q : longitudinal) (br : Q*P-P*Q = 1) :
    generatedOverParameter ((embedChart (coefficient x))⁻¹^3) V ≠
      generatedOverParameter (embedChart P) (embedChart Q) := by
  intro eqn
  apply no_position_power_in_regular_pair P Q br 2
  rw [← eqn]
  have hm : (embedChart (coefficient x))⁻¹^3 ∈
      generatedOverParameter ((embedChart (coefficient x))⁻¹^3) V :=
    Subfield.subset_closure (by simp)
  simpa using Subfield.inv_mem _ hm

end
end CubicComponentBalance.Chart
