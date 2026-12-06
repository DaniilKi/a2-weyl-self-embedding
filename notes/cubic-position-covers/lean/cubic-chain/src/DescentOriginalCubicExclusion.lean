import DescentPhysicalCertificateBatch
import DescentMarkedPrimeHandoff
import DoubleSubstitutionFormula

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open Polynomial BirationalBridge AlgebraicAnalysis.OreAssociativity
noncomputable section
attribute [-instance] positionFieldComm
attribute [local instance] GoodPairPrime.field GoodPairPrime.char GoodPairPrime.algClosed

namespace PhysicalDouble

private theorem change_sourceX {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    changeCoeffs f (sourceX R)=sourceX S := by
  change oreLift _ _ (normalCoefficient (polyDeriv R) X)=_
  rw [oreLift_coefficient]
  change normalCoefficient _ (Polynomial.map f X)=_
  rw [map_X]

private theorem change_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (inj : Function.Injective f) : Function.Injective (changeCoeffs f) := by
  intro x y same
  obtain ⟨p,rfl⟩ := normalForm_surjective _ x
  obtain ⟨q,rfl⟩ := normalForm_surjective _ y
  rw [changeCoeffs_normal,changeCoeffs_normal] at same
  apply congrArg _
  exact Polynomial.map_injective (mapRingHom f) (Polynomial.map_injective f inj) (normalForm_injective _ same)

set_option maxHeartbeats 800000 in
/-- The two right inverse words and the finite polynomial source identities
specialize in one integral domain, for one pair and one odd prime. -/
theorem common_prime_excludes_certificates {K : Type*} [Field K] [CharZero K]
    (g : Fin 2 → IntegralWeyl K) (A : SamePairModel g) (w : K)
    (h : ℕ) (a b : Polynomial K) (p q : Fin 2 → Polynomial (Polynomial K))
    (pair : ∀ j, g j=normalForm (polyDeriv K) (p j)) (lead : 2*X*a=X^h)
    (cert : ∀ j, integralRow w h (p j).natDegree a b (p j)=
      (sourceX K)^((p j).natDegree*(h+1))*normalForm (polyDeriv K) (q j)) : False := by
  classical
  obtain ⟨U⟩ := enclose_polynomial_rows A.A A.finiteType w a b p q
  let B := U.B
  let i := U.B.val.toRingHom
  let incl : A.A →+* B := {
    toFun := fun x => ⟨x.1,U.contains x.2⟩
    map_one' := rfl
    map_zero' := rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }
  let c := fun j => incl (A.coeff j)
  let m := fun j => (p j).natDegree
  have fi : Function.Injective i := Subtype.val_injective
  have iw : i U.val=w := U.val_eq
  have la : U.left.map i=a := U.left_eq
  have lb : U.right.map i=b := U.right_eq
  have pp (j : Fin 2) : (U.input j).map (mapRingHom i)=p j := U.input_eq j
  have qq (j : Fin 2) : (U.output j).map (mapRingHom i)=q j := U.output_eq j
  have actual (j : Fin 2) : A.words.pair c j=normalForm (polyDeriv B) (U.input j) := by
    apply change_injective i fi
    rw [changeCoeffs_normal,pp]
    exact (eval_base_change i c (A.words.rows j)).trans ((A.physical j).trans (pair j))
  have leading : 2*X*U.left=X^h := by
    apply Polynomial.map_injective i fi
    simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,map_X,la] using lead
  have num (j : Fin 2) : integralRow U.val h (m j) U.left U.right (U.input j)=
      (sourceX B)^(m j*(h+1))*normalForm (polyDeriv B) (U.output j) := by
    apply change_injective i fi
    rw [integral_row_base_change,map_mul,map_pow,change_sourceX i,changeCoeffs_normal i (U.output j),iw,la,lb,pp j,qq j]
    exact cert j
  let := U.finiteType
  obtain ⟨G⟩ := same_pair_good_prime A B incl 1 one_ne_zero 2
  let f := G.point
  have two : (2:G.k)≠0 := by
    intro zero
    have div := (CharP.cast_eq_zero_iff G.k G.p 2).mp zero
    exact (not_le_of_gt G.large) (Nat.le_of_dvd (by decide) div)
  let v := f U.val
  let left := U.left.map f
  let right := U.right.map f
  have ld : 2*X*left=X^h := by
    simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_ofNat,map_X] using congrArg (Polynomial.map f) leading
  let twist := targetPolynomial right/RatFunc.X^h
  have resid : targetPolynomial right=RatFunc.X^h*twist := (mul_div_cancel₀ _ (pow_ne_zero _ RatFunc.X_ne_zero)).symm
  obtain ⟨hn,exclude⟩ := G.no_polynomial_rows_at_double v two twist
  apply exclude
  intro j
  let input := (U.input j).map (mapRingHom f)
  let output := (U.output j).map (mapRingHom f)
  have deg0 : (U.input j).natDegree=m j := by
    exact (natDegree_map_eq_of_injective (f:=mapRingHom i) (Polynomial.map_injective i fi) (U.input j)).symm.trans
      (congrArg Polynomial.natDegree (pp j))
  have deg : input.natDegree ≤ m j := le_trans natDegree_map_le deg0.le
  have same : A.words.pair (fun l => G.point (incl (A.coeff l))) j=normalForm (polyDeriv G.k) input := by
    exact (eval_base_change f c (A.words.rows j)).symm.trans
      ((congrArg (changeCoeffs f) (actual j)).trans (changeCoeffs_normal f (U.input j)))
  have finite : integralRow v h (m j) left right input=
      (sourceX G.k)^(m j*(h+1))*normalForm (polyDeriv G.k) output := by
    have specialized := congrArg (changeCoeffs f) (num j)
    rw [integral_row_base_change,map_mul,map_pow,change_sourceX f,changeCoeffs_normal f (U.output j)] at specialized
    exact specialized
  refine ⟨output,?_⟩
  rw [same,ramifiedSubstitution_double_row]
  exact (polynomial_certificate_iff (ratOre G.k) (fun t => (ratOre_polynomial t).symm) two v h (m j)
    left right twist ld resid input output deg).mpr finite

end PhysicalDouble

open PhysicalDouble

/-- No regular longitudinal unit Weyl pair regenerates a rational cubic
position cover over ℚ(r) with any rational scalar momentum twist. -/
theorem original_cubic_no_regeneration (u h : positionField) (P Q : longitudinal)
    (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3) :
    generatedOverParameter u (twistedMomentum u h)≠generatedOverParameter (embedChart P) (embedChart Q) := by
  intro regenerates
  obtain ⟨M⟩ := geometric_marked_physical_pair u h P Q unit degree regenerates
  let K := AlgebraicClosure BaseLine
  let g : Fin 2 → IntegralWeyl K := ![normalForm (polyDeriv K) M.p,normalForm (polyDeriv K) M.q]
  obtain ⟨A⟩ := physical_pair_spreads M.p M.q M.unit M.generates
  obtain ⟨n,a,b,l,r,lead,left,right⟩ := marked_polynomial_certificates M unit
  refine common_prime_excludes_certificates g A M.w n a b ![M.p,M.q] ![l,r] (by intro j; fin_cases j <;> rfl) lead ?_
  intro j
  fin_cases j
  · exact left
  · exact right

#print axioms CubicDescentAssembly.PhysicalDouble.common_prime_excludes_certificates
#print axioms CubicDescentAssembly.original_cubic_no_regeneration
end
end CubicDescentAssembly
