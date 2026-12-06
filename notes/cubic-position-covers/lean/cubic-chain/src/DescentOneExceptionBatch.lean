-- Normalized target sheets and the remaining marked simple companion.
import DescentRemainingPlacementsBatch
import NoncyclicChebyshevTarget

-- DescentNormalizedTargetSheets.lean SHA256 e86c480e3f0a38f472d44153becddcc1953a0578cdb47b22051d70b54ee35957

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre
open scoped Classical
noncomputable section
attribute [-instance] positionFieldComm
variable {k K : Type*} [Field k] [Field K] [CharZero K] [IsAlgClosed K]

/-- Reduced polynomial presentations of the same rational function
differ by one common nonzero constant. -/
theorem reduced_presentation_scale (z : RatFunc k) (A B : k[X]) (bn : B≠0)
    (cop : IsCoprime A B) (value : z=algebraMap _ _ A / algebraMap _ _ B) :
    ∃ l : k, l≠0 ∧ z.num=C l*A ∧ z.denom=C l*B := by
  have cross := (RatFunc.num_mul_eq_mul_denom_iff bn).mpr value
  obtain ⟨H,d⟩ := cop.symm.dvd_of_dvd_mul_left (show B∣A*z.denom from ⟨z.num,cross.symm.trans (mul_comm _ _)⟩)
  have n : z.num=H*A := by
    apply mul_right_cancel₀ bn
    rw [cross,d]; ring
  have u := z.isCoprime_num_denom.isUnit_of_dvd' (show H∣z.num from ⟨A,n⟩) (show H∣z.denom from ⟨B,d.trans (mul_comm _ _)⟩)
  have ch := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u)
  refine ⟨H.coeff 0,fun zero => u.ne_zero (ch.trans (zero ▸ map_zero _)),?_,?_⟩
  · rw [←ch,n]
  · rw [←ch,d,mul_comm]

theorem reciprocal_shifted_pair (v : RatFunc k) (c : k) (nz : v-RatFunc.C c≠0) :
    let z := (v-RatFunc.C c)⁻¹
    ∃ l : k, l≠0 ∧ z.num=C l*v.denom ∧ z.denom=C l*(v.num-C c*v.denom) := by
  intro z
  let P := v.num-C c*v.denom
  have dn := RatFunc.algebraMap_ne_zero v.denom_ne_zero
  have shifted : v-RatFunc.C c=algebraMap _ (RatFunc k) P / algebraMap _ _ v.denom := by
    conv_lhs => rw [←v.num_div_denom]
    simp only [P,map_sub,map_mul,RatFunc.algebraMap_C]
    field_simp
  have pn : P≠0 := by intro eqn; rw [shifted,eqn,map_zero,zero_div] at nz; exact nz rfl
  have cop : IsCoprime v.denom P := by
    obtain ⟨a,b,id⟩ := v.isCoprime_num_denom
    refine ⟨b+a*C c,a,?_⟩
    unfold P; linear_combination id
  apply reduced_presentation_scale _ _ _ pn cop
  change (v-RatFunc.C c)⁻¹=_
  rw [shifted,inv_div]

private theorem root_at_value (N D : K[X]) (a : K) :
    (pointFactor N D (fibreValue N D a)).eval a=0 := by
  by_cases pole : D.eval a=0
  · simpa [fibreValue,pointFactor,pole] using pole
  · simp [fibreValue,pointFactor,pole]

/-- The projective target chart 1/(z−c) preserves the actual finite
source index. It sends an original pole to zero in the new affine chart. -/
theorem recentered_sheet_index (N D : K[X]) (c l a w : K) (ln : l≠0) (cop : IsCoprime N D)
    (j : ℕ) (positive : 0<j)
    (old : fibreValue N D a=(if w=0 then none else some (c+w⁻¹)))
    (originalIndex : fibreIndex N D a=j) :
    let A := C l*D
    let B := C l*(N-C c*D)
    fibreValue A B a=some w ∧ fibreIndex A B a=j := by
  intro A B
  let t := fibreValue N D a
  have red (dead : D.eval a=0) : N.eval a≠0 := by
    obtain ⟨p,q,id⟩ := cop; intro zero; have h := congrArg (eval a) id; simp [dead,zero] at h
  have newRed (dead : B.eval a=0) : A.eval a≠0 := by
    intro zero
    have dz : D.eval a=0 := by simpa [A,ln] using zero
    exact red dz (by simpa [B,dz,ln] using dead)
  have oldRoot := root_at_value N D a
  have oldIndex := (finite_fibre_index N D a _ red oldRoot).2.symm.trans originalIndex
  change (pointFactor N D t).rootMultiplicity a=j at oldIndex
  change (pointFactor N D t).eval a=0 at oldRoot
  have rel : ∃ m : K, m≠0 ∧ pointFactor A B (some w)=C m*pointFactor N D t := by
    change t=(if w=0 then none else some (c+w⁻¹)) at old
    by_cases wz : w=0
    · subst w; simp only [ite_true] at old
      exact ⟨l,ln,by simp [pointFactor,old,A]⟩
    · rw [ite_eq_right wz] at old
      refine ⟨-(l*w),neg_ne_zero.mpr (mul_ne_zero ln wz),?_⟩
      simp only [old,pointFactor,A,B,map_neg,map_add,map_mul]
      have inv : C w*C w⁻¹=1 := by rw [←map_mul,mul_inv_cancel₀ wz,map_one]
      linear_combination -(C l*D)*inv
  obtain ⟨m,mn,fac⟩ := rel
  have newRoot : (pointFactor A B (some w)).eval a=0 := by rw [fac,eval_mul,oldRoot,mul_zero]
  obtain ⟨value,index⟩ := finite_fibre_index A B a _ newRed newRoot
  have nonzero : pointFactor N D t≠0 := by
    intro zero; have same : (0:ℕ)=j := by simpa [zero] using oldIndex
    omega
  rw [fac,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr mn) nonzero),rootMultiplicity_C,zero_add,oldIndex] at index
  exact ⟨value,index⟩

private theorem shifted_max_degree (N D : k[X]) (c : k) :
    max D.natDegree (N-C c*D).natDegree=max N.natDegree D.natDegree := by
  have low := natDegree_sub_le N (C c*D)
  have bound := natDegree_C_mul_le c D
  have high := natDegree_add_le (N-C c*D) (C c*D)
  rw [sub_add_cancel] at high
  omega

theorem normalized_target_simple_data {r : K} (hr : Transcendental ℚ r) (u : positionField)
    (b : Option BaseLine) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let z := positionLineEquiv (missingTargetChart u b)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ w : Option K, w≠b.map ι → ∃ a : K, a≠0 ∧
      fibreValue (v.num.map ι) (v.denom.map ι) a=w ∧ fibreIndex (v.num.map ι) (v.denom.map ι) a=1) →
    max z.num.natDegree z.denom.natDegree=max v.num.natDegree v.denom.natDegree ∧
      ∀ w : K, ∃ a : K, a≠0 ∧ fibreValue (z.num.map ι) (z.denom.map ι) a=some w ∧
        fibreIndex (z.num.map ι) (z.denom.map ι) a=1 := by
  intro v ι z pos available
  cases b with
  | none => exact ⟨rfl,fun w => available (some w) (by simp)⟩
  | some c =>
    have shifted : z=(v-RatFunc.C c)⁻¹ := by
      change positionLineEquiv ((u-positionLineEquiv.symm (RatFunc.C c))⁻¹)=_
      rw [map_inv₀,map_sub,positionLineEquiv.apply_symm_apply]
    have nz : v-RatFunc.C c≠0 := by
      intro dead; rw [sub_eq_zero.mp dead] at pos; simp at pos
    obtain ⟨l,ln,n,d⟩ := reciprocal_shifted_pair v c nz
    rw [←shifted] at n d
    refine ⟨by rw [n,d,natDegree_C_mul ln,natDegree_C_mul ln,shifted_max_degree],?_⟩
    intro w
    let t : Option K := if w=0 then none else some (ι c+w⁻¹)
    have other : t≠(some c).map ι := by by_cases zero : w=0 <;> simp [t,zero]
    obtain ⟨a,an,old,one⟩ := available t other
    have lK := (map_ne_zero_iff ι ι.injective).mpr ln
    have sheet := recentered_sheet_index (v.num.map ι) (v.denom.map ι) (ι c) (ι l) a w lK
      (v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)) 1 (by decide) old one
    refine ⟨a,an,?_⟩
    simpa only [n,d,Polynomial.map_mul,Polynomial.map_sub,map_C] using sheet

/-- One base-rational exceptional fibre and simple sheets elsewhere give
a genuine polynomial normal form for both physical generators after a
single change of target coordinate. Their induced rational actions still
have unit commutator, for every original rational twist. -/
theorem one_exception_affine_pair {r : K} (hr : Transcendental ℚ r) (u h : positionField)
    (P Q : longitudinal) (unit : Q*P-P*Q=1) (b : Option BaseLine) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ w : Option K, w≠b.map ι → ∃ a : K, a≠0 ∧
      fibreValue (v.num.map ι) (v.denom.map ι) a=w ∧ fibreIndex (v.num.map ι) (v.denom.map ι) a=1) →
    generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q) →
    ∃ (φ : K → longitudinal →+* LocalDivision K 0) (p q : Polynomial (Polynomial K)),
      (∀ t : K, φ t P=p.eval₂ ((finiteScalar t 0).comp targetPolynomial) (localDerivative K 0) ∧
        φ t Q=q.eval₂ ((finiteScalar t 0).comp targetPolynomial) (localDerivative K 0)) ∧
      let action (o : Polynomial (Polynomial K)) := o.eval₂ (rationalMultiplication.comp targetPolynomial) rationalDerivation.toLinearMap
      action q*action p-action p*action q=1 := by
  intro v ι pos simple eqn
  let z := missingTargetChart u b
  have ez := (missing_target_field u h (regenerative_derivative_ne u h P Q unit eqn) b).trans eqn
  have hn := regenerative_derivative_ne z h P Q unit ez
  obtain ⟨deg,finite⟩ := normalized_target_simple_data hr u b pos simple
  obtain ⟨φ,rep⟩ := physical_affine_polynomial_operators hr z h hn (deg.symm ▸ pos) finite
  obtain ⟨p,pa⟩ := rep P (by rw [ez]; exact Subfield.subset_closure (by simp))
  obtain ⟨q,qa⟩ := rep Q (by rw [ez]; exact Subfield.subset_closure (by simp))
  refine ⟨φ,p,q,fun t => ⟨pa t,qa t⟩,?_⟩
  apply ProjectiveShift.affine_unit_transfers
  apply sub_eq_iff_eq_add.mpr
  simpa only [(φ 0).map_mul,(φ 0).map_add,(φ 0).map_one,pa,qa] using congrArg (φ 0) (sub_eq_iff_eq_add.mp unit)

#print axioms one_exception_affine_pair
#print axioms normalized_target_simple_data
#print axioms reduced_presentation_scale
#print axioms reciprocal_shifted_pair
#print axioms recentered_sheet_index
end
end CubicDescentAssembly

-- DescentCompanionObservable.lean SHA256 31df2b4ef769b3c89a54bbe9486b708f9c54f29c6c0cbc2443edfcc0b8f0809b

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification
noncomputable section
attribute [-instance] positionFieldComm

/-- A unit w gives even nonnegative order for w(w−1)². At adjacent
nonunits the two possible orders are 1 and −3. -/
theorem companion_observable_orders {K : Type*} [Field K] (a b : K) (N D : K[X]) (nn : N≠0) (dn : D≠0)
    (adj : fractionOrder a N D+1=fractionOrder b N D) :
    N*(N-D)^2≠0 ∧ fractionOrder a (N*(N-D)^2) (D^3) ≠ fractionOrder b (N*(N-D)^2) (D^3) := by
  have nd : N-D≠0 := by intro z; rw [sub_eq_zero.mp z] at adj; simp [fractionOrder] at adj
  have num := mul_ne_zero nn (pow_ne_zero 2 nd)
  have d2 := mul_ne_zero dn dn
  have d3 := mul_ne_zero d2 dn
  have oa := order_linear_difference a N D nn dn nd
  have ob := order_linear_difference b N D nn dn nd
  refine ⟨num,?_⟩
  unfold fractionOrder at adj ⊢
  simp only [rootMultiplicity_mul num]
  simp only [pow_succ,pow_zero,one_mul,
    rootMultiplicity_mul (mul_ne_zero nd nd),rootMultiplicity_mul d2,rootMultiplicity_mul d3]
  omega

theorem companion_physical_observable_excluded (b : BaseLine) (bn : b≠0)
    (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    let w : SourceLine := RatFunc.X/RatFunc.C b
    embedLine (w*(w-1)^2) ∉ generatedOverParameter (embedChart P) (embedChart Q) := by
  intro w mem
  let N := inParameter b.denom
  let D := x*inParameter b.num
  obtain ⟨nn,dn,rel,adj⟩ := ScaledPosition.original_parameter_fraction b bn
  have orders := companion_observable_orders 0 (2/(3*lineQ)) (onLine N) (onLine D) nn dn adj
  let U := N*(N-D)^2
  let V := D^3
  have nu : onLine U=onLine N*(onLine N-onLine D)^2 := by simp [U]
  have dv : onLine V=(onLine D)^3 := map_pow _ _ _
  have un : U≠0 := fun z => orders.1 (nu.symm.trans (z ▸ map_zero _))
  have vn : V≠0 := fun z => pow_ne_zero 3 dn (dv.symm.trans (z ▸ map_zero _))
  have frac : embedChart (coefficient V)*embedLine (w*(w-1)^2)=embedChart (coefficient U) := by
    rw [←physicalLine_chart,←physicalLine_chart,←map_mul]
    apply congrArg embedLine
    change physicalLine N=physicalLine D*w at rel
    simp only [V,U,map_pow,map_mul,map_sub,rel]; ring
  have equal := regular_pair_requires_line_balance (RingHom.id LineField) P Q unit U V un vn _ frac mem
  simp only [Polynomial.map_id,RingHom.id_apply] at equal
  change fractionOrder 0 (onLine U) (onLine V)=fractionOrder (2/(3*lineQ)) (onLine U) (onLine V) at equal
  rw [nu,dv] at equal
  exact orders.2 equal

private theorem actual_fibre_zero {k : Type*} [Field k] (N D : Polynomial k) (a : k) :
    (pointFactor N D (fibreValue N D a)).eval a=0 := by
  by_cases pole : D.eval a=0
  · simp [fibreValue,pointFactor,pole]
  · simp [fibreValue,pointFactor,pole]

/-- A wholly missing constant fibre and a geometric double in the fibre
of t=0 force the companion observable on the original source coordinate. -/
theorem original_companion_observable {k K : Type*} [Field k] [Field K] [CharZero k] [CharZero K]
    (ι : k →+* K) (v : RatFunc k) (deg : max v.num.natDegree v.denom.natDegree=3)
    (t : Option k) (l : k) (ln : l≠0) (missing : pointFactor v.num v.denom t=C l)
    (a : K) (an : a≠0)
    (double : ((pointFactor v.num v.denom (fibreValue v.num v.denom 0)).map ι).rootMultiplicity a=2) :
    ∃ b : k, b≠0 ∧ ι b=a ∧
      (RatFunc.X/RatFunc.C b)*(RatFunc.X/RatFunc.C b-1)^2 ∈ positionSpan v := by
  let w := fibreValue v.num v.denom 0
  let G := pointFactor v.num v.denom w
  have zero : G.eval 0=0 := actual_fibre_zero _ _ _
  have cap : G.natDegree≤3 := by
    unfold G
    cases w with
    | none => exact (le_max_right _ _).trans deg.le
    | some s => exact (natDegree_sub_le _ _).trans ((max_le_max_left _ (natDegree_C_mul_le _ _)).trans deg.le)
  have full : G.natDegree=3 := by
    by_contra dead
    have wt := low_degree_fibre_unique v 3 (by decide) deg w t (by change G.natDegree<3; omega) (by simp [missing])
    change (pointFactor v.num v.denom w).eval 0=0 at zero
    rw [wt,missing,eval_C] at zero; exact ln zero
  obtain ⟨b,ab,bn,form⟩ := simple_companion_double_descends ι G full 0 a (by simpa using Ne.symm an)
    (by simpa only [zero,map_zero,sub_zero] using double)
  have g : G≠0 := by intro dead; rw [dead,natDegree_zero] at full; omega
  have cN := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr (leadingCoeff_ne_zero.mpr g)
  have bN := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr (Ne.symm bn)
  have lN := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr ln
  obtain ⟨p,q,f⟩ := point_factor_coefficients w v.num v.denom
  obtain ⟨h,j,s⟩ := point_factor_coefficients t v.num v.denom
  have member := pencil_ratio_mem v p q h j
  rw [f,s,missing] at member
  change (algebraMap _ (RatFunc k)) G / (algebraMap _ (RatFunc k)) (C l) ∈ positionSpan v at member
  rw [form,zero,map_zero,add_zero,sub_zero,map_mul,map_pow,map_mul,map_sub,RatFunc.algebraMap_X,
    RatFunc.algebraMap_C,RatFunc.algebraMap_C,RatFunc.algebraMap_C] at member
  let S := positionSpan v
  refine ⟨b,Ne.symm bn,ab,?_⟩
  have scaled := S.div_mem (S.mul_mem member (S.algebraMap_mem l))
    (S.mul_mem (S.algebraMap_mem G.leadingCoeff) (S.pow_mem (S.algebraMap_mem b) 3))
  change _/(RatFunc.C G.leadingCoeff*RatFunc.C b^3) ∈ S at scaled
  rw [RatFunc.algebraMap_eq_C] at scaled
  convert scaled using 1
  field_simp <;> ring

#print axioms companion_observable_orders
#print axioms companion_physical_observable_excluded
#print axioms original_companion_observable
end
end CubicDescentAssembly
