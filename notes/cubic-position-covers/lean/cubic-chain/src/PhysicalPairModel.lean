import SamePairModel
import DescentCubicBirationalModel

namespace BirationalBridge
open CubicDescentAssembly CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open Polynomial AlgebraicAnalysis AlgebraicAnalysis.Weyl OreDivision OreAssociativity CubicRamification CubicScaledOre
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

private def affineChartAmbient (K : Type*) [Field K] [CharZero K] :
    OreAmbient K[X] (LocalDivision K 0) (polyDeriv K) where
  embed := (finiteScalar (0:K) 0).comp targetPolynomial
  x := localDerivative K 0
  relation p := by
    have rule := finite_scalar_derivative (targetPolynomial p) (0:K) 0
    have h : targetRationalDerivative (targetPolynomial p)=targetPolynomial p.derivative := by
      simp [targetRationalDerivative,targetPolynomial,RatFunc.num_algebraMap,RatFunc.denom_algebraMap]
    rw [h] at rule
    exact (sub_eq_iff_eq_add.mp rule).trans (add_comm _ _)

local instance : Algebra K (IntegralWeyl K) :=
  Weyl.Ore.ScalarAlgebra.normalOreAlgebra (polyDeriv K) (fun _ => derivative_C)

/-- The affine rows are the actual two normal operators in this model.
Both ordinary coordinates have retained right fractions in those same rows. -/
theorem physical_pair_spreads (p q : K[X][X])
    (unit : affineRowAt 0 q * affineRowAt 0 p - affineRowAt 0 p * affineRowAt 0 q=1)
    (generates : affineDivision (affineRowAt 0 p) (affineRowAt 0 q)=
      affineDivision (localCoordinate K 0) (localDerivative K 0)) :
    Nonempty (SamePairModel ![normalForm (polyDeriv K) p,normalForm (polyDeriv K) q]) := by
  let γ := oreLift (polyDeriv K) (affineChartAmbient K)
  have normal (v : K[X][X]) : γ (normalForm (polyDeriv K) v)=affineRowAt 0 v :=
    (oreLift_normalForm ..).trans (eval₂_eq_sum ..).symm
  obtain ⟨e,ex,ed,es⟩ := affine_normal_model K
  let := Simplicity.isSimpleRing_weylAlg K 1
  have inj : Function.Injective γ := by
    intro a b h
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact congrArg e ((γ.comp e.toRingHom).injective h)
  have coord : γ (ordinaryLetters K 0)=localCoordinate K 0 := by
    change γ (normalCoefficient (polyDeriv K) X)=_
    rw [show γ (normalCoefficient (polyDeriv K) X)=(finiteScalar (0:K) 0) (targetPolynomial X) from oreLift_coefficient ..]
    change meromorphicLocal 0 (finiteExpansion 0 (algebraMap (Polynomial K) (RatFunc K) X))=_
    rw [finiteExpansion_poly,meromorphic_series]
    change seriesEmbedding 0 ((Polynomial.taylor 0 X : Polynomial K) : PowerSeries K)=_
    simp [localCoordinate]
  have deriv : γ (ordinaryLetters K 1)=localDerivative K 0 := oreLift_variable ..
  have scal (s : K) : γ (scalarLetter K s)=seriesEmbedding 0 (PowerSeries.C s) := by
    change γ (normalCoefficient (polyDeriv K) (C s))=_
    rw [show γ (normalCoefficient (polyDeriv K) (C s))=(finiteScalar (0:K) 0) (targetPolynomial (C s)) from oreLift_coefficient ..]
    change meromorphicLocal 0 (finiteExpansion 0 (algebraMap (Polynomial K) (RatFunc K) (C s)))=_
    rw [finiteExpansion_poly,meromorphic_series]
    change seriesEmbedding 0 ((Polynomial.taylor 0 (C s) : Polynomial K) : PowerSeries K)=_
    rw [Polynomial.taylor_C,Polynomial.coe_C]
  let g : Fin 2 → IntegralWeyl K := ![normalForm (polyDeriv K) p,normalForm (polyDeriv K) q]
  have bp : g 1*g 0-g 0*g 1=1 := inj (by
    rw [map_sub,map_mul,map_mul,map_one]
    change γ (normalForm _ q)*γ (normalForm _ p)-γ (normalForm _ p)*γ (normalForm _ q)=1
    rwa [normal,normal])
  obtain ⟨φ,faith,left,right⟩ := residue_pair_faithful K (AlgHom.id K (IntegralWeyl K)) (g 0) (g 1) bp
  let f := γ.comp φ.toRingHom
  have cc (s : K) : φ (algebraMap K _ s)=scalarLetter K s := φ.commutes s
  have sub : affineDivision (affineRowAt 0 p) (affineRowAt 0 q) ≤ Subfield.closure (Set.range f) := by
    apply Subfield.closure_mono
    rintro t (⟨s,rfl⟩|h)
    · exact ⟨algebraMap K _ s,(congrArg γ (cc s)).trans (scal s)⟩
    · rcases h with rfl|rfl
      · exact ⟨_,(congrArg γ left).trans (normal p)⟩
      · exact ⟨_,(congrArg γ right).trans (normal q)⟩
  have member (j : Fin 2) : γ (ordinaryLetters K j) ∈ Subfield.closure (Set.range f) := by
    apply sub
    rw [generates]
    fin_cases j
    · change γ (ordinaryLetters K 0) ∈ _
      rw [coord]; exact Subfield.subset_closure (Or.inr (by simp))
    · change γ (ordinaryLetters K 1) ∈ _
      rw [deriv]; exact Subfield.subset_closure (Or.inr (by simp))
  let := BernsteinSymbol.isNoetherian_right K 1
  choose a b bn eqn using fun j => clear_division_closure f (inj.comp faith)
    OreRightIntersection.rightOreCondition_of_isNoetherian (member j)
  choose row rr using fun j : Fin 2 => presented_words e.toRingHom (ordinaryLetters K) ex ed es (e.symm (g j))
  choose aw aa using fun j : Fin 2 => presented_words φ.toRingHom g left right cc (a j)
  choose bw bb using fun j : Fin 2 => presented_words φ.toRingHom g left right cc (b j)
  apply spread_actual_words g row aw bw (fun j => (rr j).trans (e.apply_symm_apply _)) bp
  · intro j
    rw [aa,bb]
    exact inj ((γ.map_mul ..).trans (eqn j))
  · intro j
    rw [bb]
    exact fun h => bn j (faith (h.trans φ.map_zero.symm))

/-- Reach the modular model from the original cubic. The same normalized
chart, pair, rational shift and original source word realization are retained. -/
theorem cubic_physical_pair_spreads (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (eqn : generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q)) :
    let K := AlgebraicClosure BaseLine
    let r := algebraMap BaseLine K RatFunc.X
    ∃ (b : Option BaseLine) (p q : K[X][X]) (F : RatFunc K) (θ : Polynomial (WeylAlg ℚ 1) →+* LocalDivision K 0),
      (let z := missingTargetChart u b
       generatedOverParameter z (twistedMomentum z h)=generatedOverParameter (embedChart P) (embedChart Q) ∧
       max (positionLineEquiv z).num.natDegree (positionLineEquiv z).denom.natDegree=3) ∧
      θ X=seriesEmbedding 0 (PowerSeries.C r) ∧
      θ (C (generator ℚ 1 (.inl 0)))=affineRowAt 0 p ∧ θ (C (generator ℚ 1 (.inr 0)))=affineRowAt 0 q ∧
      wordRightFraction θ (localCoordinate K 0) ∧ wordRightFraction θ (localDerivative K 0+finiteScalar 0 0 F) ∧
      Nonempty (SamePairModel ![normalForm (polyDeriv K) p, normalForm (polyDeriv K) q]) := by
  intro K r
  obtain ⟨b,p,q,F,θ,z,d,par,left,right,fx,fd,_,gen⟩ := geometric_cubic_birational_model u h P Q unit degree eqn
  refine ⟨b,p,q,F,θ,⟨z,d⟩,par,left,right,fx,fd,physical_pair_spreads p q ?_ gen⟩
  have hbr := freeWeylGenerator_commutator (Matrix.J (Fin 1) ℚ) (.inr 0) (.inl 0)
  change generator ℚ 1 (.inr 0)*generator ℚ 1 (.inl 0)-generator ℚ 1 (.inl 0)*generator ℚ 1 (.inr 0)=_ at hbr
  rw [show Matrix.J (Fin 1) ℚ (.inr 0) (.inl 0)=1 by simp [Matrix.J],map_one] at hbr
  simpa only [map_sub,map_mul,map_one,RingHom.comp_apply,left,right] using congrArg (θ.comp C) hbr

end
end BirationalBridge

#print axioms BirationalBridge.physical_pair_spreads
#print axioms BirationalBridge.cubic_physical_pair_spreads
