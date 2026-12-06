import DescentOneExceptionBatch

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicOreDescent AlgebraicAnalysis AlgebraicAnalysis.Weyl OreDivision OreAssociativity CubicRamification CubicScaledOre
noncomputable section
attribute [-instance] positionFieldComm

abbrev chartSource (P : longitudinal) : NormalOre sourceDerivation := extendChart (chartNormal P)

/-- A right fraction with a nonzero denominator, recorded before
specialization, in the source Weyl algebra with rational coefficients. -/
def hasSourceFraction (φ : WeylAlg ℚ 1 →ₐ[ℚ] longitudinal) (L : NormalOre sourceDerivation) : Prop :=
  ∃ n d : Polynomial (WeylAlg ℚ 1), chartSource (polynomialMap φ d)≠0 ∧
    L*chartSource (polynomialMap φ d)=chartSource (polynomialMap φ n)

private theorem source_evaluation_faithful : Function.Injective globalEval := by
  letI : CharZero Ambient := charZero_of_injective_ringHom (chartScalar.comp (MvPolynomial.C : ℚ →+* A)).injective
  exact evaluate_faithful positionField genericDerivative genericPosition source_stable derivative_position_relation
    (fun _ ha => positions_commute ha (regularPositions_le regularInverse))

/-- Equality with the original generated division field clears both
inverse expressions in the same polynomial Weyl-pair representation. -/
theorem original_inverse_right_fractions (u h : positionField) (P Q : longitudinal) (br : Q*P-P*Q=1)
    (eqn : generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q)) :
    ∃ φ : WeylAlg ℚ 1 →ₐ[ℚ] longitudinal,
      φ (generator ℚ 1 (.inl 0))=P ∧ φ (generator ℚ 1 (.inr 0))=Q ∧
      hasSourceFraction φ (normalCoefficient sourceDerivation u) ∧ hasSourceFraction φ (genericMomentum u h) := by
  obtain ⟨φ,_,hp,hq⟩ := residue_pair_faithful ℚ (B:=longitudinal) (AlgHom.id ℚ longitudinal) P Q br
  have incl : generatedOverParameter (embedChart P) (embedChart Q)≤
      Subfield.closure (Set.range (embedChart.comp (polynomialMap φ))) := by
    apply Subfield.closure_mono
    rintro v (rfl|rfl|rfl)
    · exact ⟨Polynomial.X,congrArg embedChart (Polynomial.eval₂_X ..)⟩
    · exact ⟨Polynomial.C (generator ℚ 1 (.inl 0)),congrArg embedChart ((Polynomial.eval₂_C ..).trans hp)⟩
    · exact ⟨Polynomial.C (generator ℚ 1 (.inr 0)),congrArg embedChart ((Polynomial.eval₂_C ..).trans hq)⟩
  have project (L : NormalOre sourceDerivation) (mem : globalEval L ∈ generatedOverParameter u (twistedMomentum u h)) :
      hasSourceFraction φ L := by
    rw [eqn] at mem
    obtain ⟨n,d,live,mul⟩ := clear_weyl_polynomial_closure _ (incl mem)
    refine ⟨n,d,?_,?_⟩
    · intro dead
      apply live
      change embedChart (polynomialMap φ d)=0
      rw [←extendChart_realizes]
      change globalEval (chartSource (polynomialMap φ d))=0
      rw [dead,map_zero]
    · apply source_evaluation_faithful
      simpa only [chartSource,map_mul,extendChart_realizes,RingHom.comp_apply] using mul
  refine ⟨φ,hp,hq,project _ ?_,project _ ?_⟩
  · rw [globalEval_coeff]; exact Subfield.subset_closure (by simp)
  · rw [global_momentum]; exact Subfield.subset_closure (by simp)

theorem physical_germ_source_injective {K : Type*} [Field K] [CharZero K] (c : SourceGerm K) (m : ℕ) :
    Function.Injective (c.onOperators m) := by
  letI : CharZero (LocalDivision K m) := charZero_of_injective_ringHom (f := (seriesEmbedding m).comp PowerSeries.C)
    ((seriesEmbedding_injective m).comp (PowerSeries.C_injective (R:=K)))
  let t : positionField := ⟨genericPosition,regularPositions_le regularInverse⟩
  have dt : sourceDerivation t=1 := Subtype.ext derivative_position_relation
  apply oreLift_injective sourceDerivation (c.localTarget m) (c.onPositions m t) (c.onPositions m).injective
  · have deriv := c.onPositions_derivative m t
    rw [dt,map_one] at deriv
    exact deriv
  · intro a
    have comm : Commute a t := Subtype.ext (positions_commute a.property t.property).eq
    exact comm.map (c.onPositions m)

/-- Both cleared identities survive every normalized physical germ, with
the same nonzero denominators. This includes irregular ramified sheets. -/
theorem source_fraction_at_germ {K : Type*} [Field K] [CharZero K] (c : SourceGerm K) (m : ℕ)
    (φ : WeylAlg ℚ 1 →ₐ[ℚ] longitudinal) (L : NormalOre sourceDerivation) (witness : hasSourceFraction φ L) :
    ∃ n d : Polynomial (WeylAlg ℚ 1), c.onOperators m (chartSource (polynomialMap φ d))≠0 ∧
      c.onOperators m L*c.onOperators m (chartSource (polynomialMap φ d))=
        c.onOperators m (chartSource (polynomialMap φ n)) := by
  obtain ⟨n,d,live,rel⟩ := witness
  exact ⟨n,d,(map_ne_zero_iff _ (physical_germ_source_injective c m)).mpr live,
    ((c.onOperators m).map_mul _ _).symm.trans (congrArg (c.onOperators m) rel)⟩

#print axioms original_inverse_right_fractions
#print axioms physical_germ_source_injective
#print axioms source_fraction_at_germ
end
end CubicDescentAssembly
