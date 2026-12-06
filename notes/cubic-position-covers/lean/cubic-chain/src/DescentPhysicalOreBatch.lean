-- Generated from the physical-to-Ore bridge by pack_cyclic.py physical-ore.
import DescentRationalAction
import DescentProjectiveOreAudit
import DescentOverlapBatch
import DescentGeometricProfiles
import DescentCoveredOriginal
import CubicCoveredException

-- DescentNormalMonomials.lean SHA256 9332df89eede99627b3ee21a0dad7a0bbdc7066bc3e19c321fc3c704bec673b1

namespace CubicDescentAssembly.ProjectiveShift
open Polynomial
noncomputable section
universe u
variable {K : Type u} [Field K] [CharZero K]

def listValue {L : Type u} [Ring L] (A : NormalOperator K) (c : K →+* L) (z d : L) : L :=
  (A.terms.map fun t => c t.2.2*z^t.1*d^t.2.1).sum

/-- Every ordinary polynomial differential expression has one finite list
of monomials that realizes it under every scalar and derivative evaluation. -/
theorem normal_list_exists (p : Polynomial (Polynomial K)) : ∃ A : NormalOperator K,
    ∀ {L : Type u} [Ring L] (φ : Polynomial K →+* L) (d : L),
      listValue A (φ.comp C) (φ X) d=p.eval₂ φ d := by
  let good (p : Polynomial (Polynomial K)) := ∃ A : NormalOperator K,
    ∀ {L : Type u} [Ring L] (φ : Polynomial K →+* L) (d : L), listValue A (φ.comp C) (φ X) d=p.eval₂ φ d
  have plus (p q) (hp : good p) (hq : good q) : good (p+q) := by
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨⟨a.terms++b.terms⟩,?_⟩
    intro L _ φ d
    simpa [listValue,eval₂_add] using congrArg₂ (·+·) (ha φ d) (hb φ d)
  change good p
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact plus _ _ hp hq
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact plus _ _ hp hq
    | monomial i c =>
      refine ⟨⟨[(i,j,c)]⟩,?_⟩
      intro L _ φ d
      rw [eval₂_monomial,← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      simp [listValue]

def monomialOutput (A : NormalOperator K) (sign n : ℤ) (arg : K) : LaurentPolynomial K :=
  (A.terms.map fun t => AddMonoidAlgebra.single (n+sign*((t.1 : ℤ)-(t.2.1 : ℤ)))
    (t.2.2*(descPochhammer K t.2.1).eval arg)).sum

theorem monomialOutput_coefficient (A : NormalOperator K) (n k : ℤ) (arg : K) (sign : ℤ)
    (nonzero : sign≠0) :
    (monomialOutput A sign n arg).coeff (n+sign*k)=(normalRows A k).eval arg := by
  obtain ⟨ts⟩ := A
  induction ts with
  | nil => simp [monomialOutput,normalRows]
  | cons t ts ih =>
    rcases t with ⟨i,j,c⟩
    simp only [monomialOutput,normalRows,List.map_cons,List.sum_cons,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,eval_add] at ih ⊢
    by_cases eqn : (i : ℤ)-(j : ℤ)=k
    · simp only [eqn,ite_true,eval_mul,eval_C,ih]
    · have ne : n+sign*((i : ℤ)-(j : ℤ))≠n+sign*k := fun h => eqn (mul_left_cancel₀ nonzero (add_left_cancel h))
      simp only [ne,Ne.symm ne,eqn,ite_false,eval_zero,ih]

private theorem toRat_single (a : K) (n : ℤ) : laurentToRational (AddMonoidAlgebra.single n a)=rationalMonomial n a := by
  rw [LaurentPolynomial.single_eq_C_mul_T,laurentToRational,LaurentPolynomial.eval₂_C_mul_T]
  simp [rationalMonomial]

private abbrev coeffAction := (rationalMultiplication (K := K)).comp RatFunc.C

theorem affine_list_action (A : NormalOperator K) (n : ℤ) :
    listValue A coeffAction (rationalMultiplication RatFunc.X) rationalDerivation.toLinearMap (rationalMonomial n 1)=
      laurentToRational (monomialOutput A 1 n (n : K)) := by
  obtain ⟨ts⟩ := A
  induction ts with
  | nil => simp [listValue,monomialOutput]
  | cons t ts ih =>
    rcases t with ⟨u,v,c⟩
    simp only [listValue,monomialOutput,List.map_cons,List.sum_cons,map_add,LinearMap.add_apply] at ih ⊢
    rw [ih,toRat_single,← map_pow,Module.End.mul_apply,derivative_power_monomial]
    change RatFunc.C c*(RatFunc.X^u*rationalMonomial (n-v) _)+_=rationalMonomial _ _+_
    congr 1
    simp only [rationalMonomial,one_mul,map_mul]
    have ex : n+((u : ℤ)-(v : ℤ))=(u : ℤ)+(n-v) := by omega
    rw [ex,zpow_add₀ RatFunc.X_ne_zero (u : ℤ) (n-v),zpow_natCast]
    ring

theorem reciprocal_list_action (A : NormalOperator K) (n : ℤ) (twist : K) :
    listValue A coeffAction (rationalMultiplication RatFunc.X⁻¹) (eulerRaise twist) (rationalMonomial n 1)=
      laurentToRational (monomialOutput A (-1) n (twist-(n : K))) := by
  obtain ⟨ts⟩ := A
  induction ts with
  | nil => simp [listValue,monomialOutput]
  | cons t ts ih =>
    rcases t with ⟨u,v,c⟩
    simp only [listValue,monomialOutput,List.map_cons,List.sum_cons,map_add,LinearMap.add_apply] at ih ⊢
    rw [ih,toRat_single,← map_pow,Module.End.mul_apply,raise_power_monomial]
    change RatFunc.C c*((RatFunc.X⁻¹)^u*rationalMonomial (n+v) _)+_=rationalMonomial _ _+_
    congr 1
    simp only [rationalMonomial,one_mul,map_mul]
    have ex : n+(-1)*((u : ℤ)-(v : ℤ))= -(u : ℤ)+(n+v) := by omega
    rw [ex,zpow_add₀ RatFunc.X_ne_zero (-(u : ℤ)) (n+v),zpow_neg,zpow_natCast,inv_pow]
    ring

#print axioms normal_list_exists
#print axioms monomialOutput_coefficient
#print axioms affine_list_action
#print axioms reciprocal_list_action
end
end CubicDescentAssembly.ProjectiveShift

-- DescentPhysicalMatched.lean SHA256 5435476deb68863c09b1a944f3efea158dcdb5c4d4c6a3e817fecc9559e05643

namespace CubicDescentAssembly.ProjectiveShift
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre Polynomial
open AlgebraicAnalysis OreDivision OreAssociativity CubicOreDescent
noncomputable section
universe u
variable {K : Type u} [Field K] [CharZero K]

abbrev affineAction (A : NormalOperator K) : Module.End K (RatFunc K) := listValue A
  (rationalMultiplication.comp RatFunc.C) (rationalMultiplication RatFunc.X) rationalDerivation.toLinearMap

private abbrev inverseAction (A : NormalOperator K) (twist : K) : Module.End K (RatFunc K) := listValue A
  (rationalMultiplication.comp RatFunc.C) (rationalMultiplication RatFunc.X⁻¹) (eulerRaise twist)

/-- Actual reversal of a polynomial normal differential operator produces
the Euler-row identity in the reader's exact `MatchedCharts` representation. -/
theorem matched_lists_of_reversal (twist : K) (op rev : Polynomial (Polynomial K))
    (rep : rev.map targetPolynomial=reversedRow twist op) :
    ∃ A R : NormalOperator K, MatchedCharts A R twist ∧
      affineAction A=op.eval₂ (rationalMultiplication.comp targetPolynomial) rationalDerivation.toLinearMap := by
  obtain ⟨A,ha⟩ := normal_list_exists op
  obtain ⟨R,hr⟩ := normal_list_exists rev
  let mult := rationalMultiplication (K := K)
  let scalar : K →+* Module.End K (RatFunc K) := mult.comp RatFunc.C
  let fa := mult.comp targetPolynomial
  let fr := (mult.comp invertTarget).comp targetPolynomial
  have ca : fa.comp C=scalar := RingHom.ext (fun a => congrArg mult (RatFunc.algebraMap_C a))
  have xa : fa X=mult RatFunc.X := congrArg mult RatFunc.algebraMap_X
  have cr : fr.comp C=scalar := by apply RingHom.ext; intro t; change mult (invertTarget (targetPolynomial (C t)))=_; rw [RatFunc.algebraMap_C,invertTarget_C]; rfl
  have xr : fr X=mult RatFunc.X⁻¹ := by change mult (invertTarget (targetPolynomial X))=_; rw [RatFunc.algebraMap_X,invertTarget_X]
  have affine (B : NormalOperator K) (q : Polynomial (Polynomial K))
      (repB : listValue B (fa.comp C) (fa X) rationalDerivation.toLinearMap=q.eval₂ fa rationalDerivation.toLinearMap) :
      affineAction B=q.eval₂ fa rationalDerivation.toLinearMap := by simpa only [ca,xa] using repB
  have acts := hr fa rationalDerivation.toLinearMap
  have same : affineAction R=inverseAction A twist := by
    rw [affine _ _ acts,← eval₂_map,rep,reversedRow_eval _ _ _ _ rational_action_commutes]
    have aff := ha fr (eulerRaise twist)
    rw [cr,xr] at aff
    change _=listValue A scalar (mult RatFunc.X⁻¹) (eulerRaise twist)
    exact aff.symm
  refine ⟨A,R,matchedCharts_of_monomials _ _ _ ?_,affine _ _ (ha fa _)⟩
  intro k n
  have eqn := congrArg (fun M : Module.End K (RatFunc K) => M (rationalMonomial (n : ℤ) 1)) same
  change affineAction R (rationalMonomial (n : ℤ) 1)=inverseAction A twist (rationalMonomial (n : ℤ) 1) at eqn
  unfold affineAction inverseAction at eqn
  rw [affine_list_action,reciprocal_list_action] at eqn
  have h := congrArg (fun p : LaurentPolynomial K => p.coeff ((n : ℤ)-k)) (laurentToRational_injective eqn)
  have l := monomialOutput_coefficient R (n : ℤ) (-k) ((n : ℤ) : K) 1 (by decide)
  have r := monomialOutput_coefficient A (n : ℤ) k (twist-((n : ℤ) : K)) (-1) (by decide)
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at l r
  simpa only [Int.cast_natCast] using l.symm.trans (h.trans r)

private def ratOre : OreDivisionDerivation (RatFunc K) where
  toFun := rationalDerivation
  map_zero' := map_zero _
  map_add' := map_add _
  leibniz' a b := by change rationalDerivation (a*b)=_; rw [Derivation.leibniz]; simp [smul_eq_mul]; ring

private def localOrdinary : OreAmbient (RatFunc K) (LocalDivision K 0) ratOre where
  embed := finiteScalar 0 0
  x := localDerivative K 0
  relation a := (sub_eq_iff_eq_add.mp (finite_scalar_derivative a 0 0)).trans (add_comm _ _)

private def rationalOrdinary : OreAmbient (RatFunc K) (Module.End K (RatFunc K)) ratOre where
  embed := rationalMultiplication
  x := rationalDerivation.toLinearMap
  relation a := (sub_eq_iff_eq_add.mp (rational_action_commutes a)).trans (add_comm _ _)

private theorem lift_normal_eval {S : Type*} [Ring S] (O : OreAmbient (RatFunc K) S ratOre)
    (p : Polynomial (Polynomial K)) : oreLift ratOre O (normalForm ratOre (p.map targetPolynomial))=
      p.eval₂ (O.embed.comp targetPolynomial) O.x := by
  rw [oreLift_normalForm,← eval₂_map,eval₂_eq_sum]; rfl

/-- The physical finite chart detects equality of ordinary rational
operators, so its unit commutator acts as the identity on rational monomials. -/
theorem affine_unit_transfers (A B : Polynomial (Polynomial K))
    (unit : A.eval₂ ((finiteScalar 0 0).comp targetPolynomial) (localDerivative K 0)*
        B.eval₂ ((finiteScalar 0 0).comp targetPolynomial) (localDerivative K 0)-
      B.eval₂ ((finiteScalar 0 0).comp targetPolynomial) (localDerivative K 0)*
        A.eval₂ ((finiteScalar 0 0).comp targetPolynomial) (localDerivative K 0)=1) :
    let action (p : Polynomial (Polynomial K)) := p.eval₂ (rationalMultiplication.comp targetPolynomial) rationalDerivation.toLinearMap
    action A*action B-action B*action A=1 := by
  let L := localOrdinary (K := K)
  let R := rationalOrdinary (K := K)
  letI : CharZero (LocalDivision K 0) := charZero_of_injective_ringHom (f := finiteScalar (0 : K) 0) (finiteScalar (0 : K) 0).injective
  have faithful := oreLift_injective ratOre L (localCoordinate K 0) (finiteScalar (0 : K) 0).injective
    (by change CubicPrincipalCoefficient.bracket (seriesEmbedding 0 (PowerSeries.X : PowerSeries K)) (localDerivative K 0)=1
        simpa only [PowerSeries.derivative_X,map_one] using localDerivative_on_series (K := K) 0 PowerSeries.X)
    (fun a => by
      have c := (Commute.all (finiteExpansion 0 a) (uniformizer K)).map (meromorphicLocal 0)
      rw [uniformizer,meromorphic_series] at c; exact c)
  let Xop := fun p : Polynomial (Polynomial K) => normalForm ratOre (p.map targetPolynomial)
  have bracketEq : Xop A*Xop B-Xop B*Xop A=1 := by
    apply faithful
    simp only [map_sub,map_mul,map_one,Xop,lift_normal_eval]; exact unit
  have eqn := congrArg (oreLift ratOre R) bracketEq
  simp only [map_sub,map_mul,map_one,Xop,lift_normal_eval] at eqn
  exact eqn

#print axioms matched_lists_of_reversal
#print axioms affine_unit_transfers
end
end CubicDescentAssembly.ProjectiveShift

-- DescentPhysicalOreExclusion.lean SHA256 527283a96b216b6bb1370f9e8ca76f34c7c991bdf1c0d064b9bb773a08116aa2

namespace CubicDescentAssembly.ProjectiveShift
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre Polynomial
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

private def finiteOutput (A : OreRows K) (n : ℤ) : LaurentPolynomial K :=
  ∑ i ∈ A.support, AddMonoidAlgebra.single (n+i) ((A i).eval (n : K))

private theorem single_coeff (j k : ℤ) (c : K) : (AddMonoidAlgebra.single j c : LaurentPolynomial K).coeff k=
    if j=k then c else 0 := by simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

private theorem finiteOutput_eq (A : NormalOperator K) (n : ℤ) :
    finiteOutput (toOre A) n = monomialOutput A 1 n (n : K) := by
  ext j
  let k := j-n
  have ex : j=n+1*k := by dsimp [k]; ring
  rw [ex,monomialOutput_coefficient _ _ _ _ _ (by decide),← toOre_apply]
  simp only [finiteOutput,AddMonoidAlgebra.coeff_sum,Finset.sum_apply',single_coeff,one_mul]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ ne; rw [if_neg (fun e => ne (add_left_cancel e))]
  · intro out; simp [Finsupp.notMem_support_iff.mp out]

private theorem mapped_single (k : ℤ) (c : K) : laurentToRational (AddMonoidAlgebra.single k c)=rationalMonomial k c := by
  rw [LaurentPolynomial.single_eq_C_mul_T,laurentToRational,LaurentPolynomial.eval₂_C_mul_T]
  simp [rationalMonomial]

private theorem action_expansion (A : NormalOperator K) (n : ℤ) (c : K) : affineAction A (rationalMonomial n c)=
    ∑ i ∈ (toOre A).support, rationalMonomial (n+i) (c*((toOre A i).eval (n : K))) := by
  have scalar (m : ℤ) (a b : K) : a • rationalMonomial m b=rationalMonomial m (a*b) := by
    rw [RatFunc.smul_eq_C_mul,rationalMonomial,rationalMonomial,map_mul,mul_assoc]
  rw [← mul_one c,← scalar,map_smul,show affineAction A (rationalMonomial n 1)=_ from affine_list_action A n,
    ← finiteOutput_eq,finiteOutput,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _; rw [mapped_single,scalar,mul_one]

private def compositeOutput (A B : OreRows K) (n : ℤ) : LaurentPolynomial K :=
  ∑ j ∈ B.support, ∑ i ∈ A.support, AddMonoidAlgebra.single (n+j+i) ((B j).eval (n : K)*(A i).eval ((n+j : ℤ) : K))

private theorem composite_action (A B : NormalOperator K) (n : ℤ) :
    (affineAction A*affineAction B) (rationalMonomial n 1)=laurentToRational (compositeOutput (toOre A) (toOre B) n) := by
  simp only [Module.End.mul_apply,action_expansion B,one_mul,map_sum,action_expansion A,compositeOutput,mapped_single]

private theorem composite_diagonal (A B : OreRows K) (n : ℤ) :
    (compositeOutput A B n).coeff n=compositeCoefficient A B n 0 := by
  simp only [compositeOutput,compositeCoefficient,AddMonoidAlgebra.coeff_sum,Finset.sum_apply',single_coeff]
  apply Finset.sum_congr rfl
  intro j _; apply Finset.sum_congr rfl; intro i _
  have e : n+j+i=n ↔ i+j=0 := by omega
  exact if_congr e rfl rfl

/-- A unit commutator of the actual rational actions has unit diagonal on
every monomial in the exact Ore coefficient model. -/
theorem unit_action_diagonal (A B : NormalOperator K) (unit : affineAction A*affineAction B-affineAction B*affineAction A=1)
    (n : ℕ) : compositeCoefficient (toOre A) (toOre B) (n : ℤ) 0 - compositeCoefficient (toOre B) (toOre A) (n : ℤ) 0=1 := by
  have h := congrArg (fun M : Module.End K (RatFunc K) => M (rationalMonomial (n : ℤ) 1)) unit
  change (affineAction A*affineAction B) _-(affineAction B*affineAction A) _=rationalMonomial (n : ℤ) 1 at h
  rw [composite_action,composite_action,← map_sub,← mapped_single] at h
  have eqn := congrArg (fun p : LaurentPolynomial K => p.coeff (n : ℤ)) (laurentToRational_injective h)
  simpa only [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,composite_diagonal,single_coeff,eq_self,ite_true] using eqn

/-- For any positive-degree physical position cover, a simple physical
sheet at every geometric target value excludes a unit commutator in the
prescribed field for arbitrary rational scalar momentum twist. -/
theorem physical_two_chart_no_unit [IsAlgClosed K] {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (hn : positionDerivative u≠0) (P Q : longitudinal)
    (pm : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (qm : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h)) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ w : Option K, ∃ a : K, a≠0 ∧ fibreValue N D a=w ∧ fibreIndex N D a=1) → Q*P-P*Q≠1 := by
  intro v N D deg simple unit
  obtain ⟨twist,φ,_,forms⟩ := physical_projective_operator_forms hr u h hn deg simple
  obtain ⟨p,pr,peq,pa,_⟩ := forms P pm
  obtain ⟨q,qr,qeq,qa,_⟩ := forms Q qm
  obtain ⟨A,AR,ga,actA⟩ := matched_lists_of_reversal twist q qr qeq
  obtain ⟨B,BR,gb,actB⟩ := matched_lists_of_reversal twist p pr peq
  obtain ⟨n,obs⟩ := matched_bracket_monomial_witness A AR B BR twist ga gb
  apply obs (unit_action_diagonal A B ?_ n)
  rw [actA,actB]
  apply affine_unit_transfers
  apply sub_eq_iff_eq_add.mpr
  simpa only [φ.map_mul,φ.map_one,φ.map_add,pa,qa] using congrArg φ (sub_eq_iff_eq_add.mp unit)

/-- The all-simple projective branch, directly for the original field
generation question over ℚ(r), without assuming a nonzero derivative. -/
theorem simple_projective_no_regeneration [IsAlgClosed K] {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ w : Option K, ∃ a : K, a≠0 ∧ fibreValue N D a=w ∧ fibreIndex N D a=1) →
    generatedOverParameter u (twistedMomentum u h)≠generatedOverParameter (embedChart P) (embedChart Q) := by
  intro v N D deg simple eqn
  apply physical_two_chart_no_unit hr u h (regenerative_derivative_ne u h P Q unit eqn) P Q _ _ deg simple unit
  · rw [eqn]; exact Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · rw [eqn]; exact Subfield.subset_closure (by simp)

#print axioms unit_action_diagonal
#print axioms physical_two_chart_no_unit
#print axioms simple_projective_no_regeneration
end
end CubicDescentAssembly.ProjectiveShift

-- DescentCoveredExceptionalTarget.lean SHA256 6977a6d4c7fb9e7320284d0a4e2c41828b04f6d9258c27d2600c7838f082e038

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification Polynomial
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- For a covered actual cubic with a regular unit pair in the twisted
field, exactly the remaining interior triple placement is possible. Its
observable already belongs to the original untransformed target line. -/
theorem covered_pair_requires_original_observable {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (hn : positionDerivative u≠0) (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (pm : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (qm : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h)) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    max v.num.natDegree v.denom.natDegree=3 →
    (∀ b : K, ∃ a : K, a≠0 ∧ D.eval a≠0 ∧ N.eval a/D.eval a=b) →
    (∃ a : K, a≠0 ∧ D.eval a=0) →
    ∃ B : BaseLine, B≠0 ∧ fibreIndex N D (3*(ι B))=3 ∧
      (RatFunc.X/RatFunc.C B)^2*((RatFunc.X/RatFunc.C B)-9)/((RatFunc.X/RatFunc.C B)-1) ∈ positionSpan v := by
  classical
  intro v ι N D degree covered pole
  obtain ⟨zero,inf⟩ := covered_cubic_requires_two_double_marks hr u h hn P Q unit pm qm degree covered pole
  have valid : max N.natDegree D.natDegree=3 := by simpa only [N,D,natDegree_map_eq_of_injective ι.injective] using degree
  have dn : D≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr v.denom_ne_zero
  have cop : IsCoprime N D := v.isCoprime_num_denom.map (mapRingHom ι)
  have nc (s : K) : N-C s*D ≠ 0 := by
    intro hz
    have eqn := sub_eq_zero.mp hz
    have cd := natDegree_eq_zero_of_isUnit (cop.symm.isUnit_of_dvd ⟨C s,eqn.trans (mul_comm _ _)⟩)
    have low := natDegree_C_mul_le s D
    rw [← eqn,cd] at low; omega
  have red (a : K) (dz : D.eval a=0) : N.eval a≠0 := by
    intro nz
    obtain ⟨f,g,id⟩ := cop
    have contra := congrArg (eval a) id
    simp [nz,dz] at contra
  have bad : ¬∀ w : Option K, ∃ a : K, a≠0 ∧ fibreValue N D a=w ∧ fibreIndex N D a=1 :=
    fun simple => ProjectiveShift.physical_two_chart_no_unit hr u h hn P Q pm qm (degree ▸ (by decide : 0 < 3)) simple unit
  obtain ⟨w,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨z,zn,zval,one|three⟩ := cubic_odd_preimage N D dn nc red valid zero inf w
  · exact (bad ⟨z,zn,zval,one⟩).elim
  have iz : fibreIndex v.num v.denom 0=2 := by
    rw [← finite_index_base_change ι]; simpa only [map_zero] using zero
  have ii : infinityIndex v.num v.denom=2 := by rw [← infinity_index_base_change ι]; exact inf
  obtain ⟨B,bn,centre,obs⟩ := original_double_marks_triple_observable ι v degree iz ii z zn three
  exact ⟨B,bn,centre ▸ three,obs⟩

#print axioms covered_pair_requires_original_observable
end
end CubicDescentAssembly
