import DescentShiftedSourceAction
import DescentAffineReductionBatch

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open AlgebraicAnalysis AlgebraicAnalysis.Weyl OreDivision OreAssociativity CubicRamification CubicScaledOre
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

def affineRowAt (b : K) (p : Polynomial (Polynomial K)) : LocalDivision K 0 :=
  p.eval₂ ((finiteScalar b 0).comp targetPolynomial) (localDerivative K 0)

def wordRightFraction {L : Type*} [DivisionRing L] (θ : Polynomial (WeylAlg ℚ 1) →+* L) (v : L) : Prop :=
  ∃ n d, θ d≠0 ∧ v*θ d=θ n

/-- All finite normal forms come from maps on the full rational-coefficient
source Ore ring. This keeps denominator information in the same realizations. -/
theorem faithful_affine_rows {r : K} (hr : Transcendental ℚ r) (u h : positionField) (hn : positionDerivative u≠0) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ b : K, ∃ a : K, a≠0 ∧ fibreValue N D a=some b ∧ fibreIndex N D a=1) →
    ∃ (F : RatFunc K) (Γ : K → NormalOre sourceDerivation →+* LocalDivision K 0),
      (∀ b, Function.Injective (Γ b)) ∧
      Γ 0 (chartSource (coefficient (x*y)))=seriesEmbedding 0 (PowerSeries.C r) ∧
      Γ 0 (normalCoefficient sourceDerivation u)=localCoordinate K 0 ∧
      Γ 0 (genericMomentum u h)=localDerivative K 0+finiteScalar 0 0 F ∧
      ∀ P : longitudinal, embedChart P ∈ generatedOverParameter u (twistedMomentum u h) →
        ∃ op : Polynomial (Polynomial K), ∀ b, Γ b (chartSource P)=affineRowAt b op := by
  classical
  intro v N D pos simple
  obtain ⟨F,c,reg⟩ := simple_sheets_common_translation hr u h pos simple
  choose Γ inj fixed mom using fun b => faithful_shifted_source (c b) u h hn b (finiteExpansion b F) (reg b).2.1 0
  choose φ regular rows using fun b => physical_sheet_action (c b) u h hn b (finiteExpansion b F)
    (reg b).2.1 (reg b).2.2 0
  refine ⟨F,Γ,inj,?_,?_,mom 0,?_⟩
  · rw [chart_source_parameter,fixed,(c 0).base_constant,(reg 0).1]
  · rw [fixed]
    have E := congrArg (meromorphicLocal 0) (reg 0).2.1
    rw [meromorphicGerm_at,meromorphic_series,map_zero,zero_add] at E
    exact E
  · intro P member
    obtain ⟨t,rep⟩ := regular_twisted_expression P u.property h.property hn member
    choose a spec using fun i => physical_coefficient_specialization hr u (position_transcendental u pos) (t.coeff i)
    obtain ⟨p,normal⟩ := ordinary_row_for_shift F a t.natDegree
    have ordinary (b : K) : p.eval₂ (finiteScalar b 0) (localDerivative K 0)=φ b P := by
      rw [normal 0 _ _ (fun f => finite_scalar_derivative f b 0),rows b P t rep,eval₂_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [← spec i (c b) b (reg b).1 (reg b).2.1 0]; rfl
    have source (b : K) : Γ b (chartSource P)=φ b P := by
      rw [prescribed_row_in_source P u h t rep,map_sum,rows b P t rep,eval₂_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,map_pow,fixed,mom]; rfl
    obtain ⟨op,eqn⟩ := polynomial_row_of_finite_regular p (fun b => by
      rw [eval₂_map]; change p.eval₂ (finiteScalar b 0) (localDerivative K 0) ∈ _; rw [ordinary]; exact regular b P)
    refine ⟨op,fun b => ?_⟩
    rw [affineRowAt,←eval₂_map,eqn,ordinary,source]

/-- With generation, the very same two polynomial target operators having
unit commutator give inverse right fractions for z and ∂+F. Their Weyl
words use only the two operators and the original scalar parameter r. -/
theorem affine_pair_inverse_words {r : K} (hr : Transcendental ℚ r) (u h : positionField) (P Q : longitudinal)
    (unit : Q*P-P*Q=1)
    (eqn : generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q)) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ b : K, ∃ a : K, a≠0 ∧ fibreValue N D a=some b ∧ fibreIndex N D a=1) →
    ∃ (p q : Polynomial (Polynomial K)) (F : RatFunc K) (θ : Polynomial (WeylAlg ℚ 1) →+* LocalDivision K 0),
      θ X=seriesEmbedding 0 (PowerSeries.C r) ∧
      θ (C (generator ℚ 1 (.inl 0)))=affineRowAt 0 p ∧ θ (C (generator ℚ 1 (.inr 0)))=affineRowAt 0 q ∧
      (let act (o : Polynomial (Polynomial K)) := o.eval₂ (rationalMultiplication.comp targetPolynomial) rationalDerivation.toLinearMap
       act q*act p-act p*act q=1) ∧
      wordRightFraction θ (localCoordinate K 0) ∧ wordRightFraction θ (localDerivative K 0+finiteScalar 0 0 F) := by
  intro v N D pos simple
  obtain ⟨F,Γ,inj,param,z,d,rows⟩ := faithful_affine_rows hr u h (regenerative_derivative_ne u h P Q unit eqn) pos simple
  obtain ⟨p,pa⟩ := rows P (by rw [eqn]; exact Subfield.subset_closure (by simp))
  obtain ⟨q,qa⟩ := rows Q (by rw [eqn]; exact Subfield.subset_closure (by simp))
  obtain ⟨χ,hp,hq,zfrac,dfrac⟩ := original_inverse_right_fractions u h P Q unit eqn
  let ι := (Γ 0).comp (extendChart.comp chartNormal)
  let θ := ι.comp (polynomialMap χ)
  have frac (L : NormalOre sourceDerivation) (live : hasSourceFraction χ L) : wordRightFraction θ (Γ 0 L) := by
    obtain ⟨n,d,live,rep⟩ := live
    exact ⟨n,d,(map_ne_zero_iff _ (inj 0)).mpr live,((Γ 0).map_mul _ _).symm.trans (congrArg (Γ 0) rep)⟩
  refine ⟨p,q,F,θ,?_,?_,?_,?_,z ▸ frac _ zfrac,d ▸ frac _ dfrac⟩
  · change ι (polynomialMap χ X)=_
    rw [show polynomialMap χ X=coefficient (x*y) from eval₂_X ..]; exact param
  · change ι (polynomialMap χ (C _))=_
    rw [show polynomialMap χ (C (generator ℚ 1 (.inl 0)))=χ _ from eval₂_C ..,hp]; exact pa 0
  · change ι (polynomialMap χ (C _))=_
    rw [show polynomialMap χ (C (generator ℚ 1 (.inr 0)))=χ _ from eval₂_C ..,hq]; exact qa 0
  · apply ProjectiveShift.affine_unit_transfers
    apply sub_eq_iff_eq_add.mpr
    have hP : ι P=affineRowAt 0 p := pa 0
    have hQ : ι Q=affineRowAt 0 q := qa 0
    simpa only [map_mul,map_add,map_one,hP,hQ,affineRowAt] using congrArg ι (sub_eq_iff_eq_add.mp unit)

#print axioms faithful_affine_rows
#print axioms affine_pair_inverse_words
end
end CubicDescentAssembly
