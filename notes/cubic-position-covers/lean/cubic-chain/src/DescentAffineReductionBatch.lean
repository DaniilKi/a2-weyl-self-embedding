-- All remaining physical cubics in a single affine target with a ramified obstruction.
import DescentOneExceptionBatch
import DescentRegularMate

-- DescentUniqueExceptionalChart.lean SHA256 06d257380dc0ed8201d3dea26616e875446e7b8b89487f23c773da5a08bded62

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem value_base_change {k : Type*} [Field k] (ι : k →+* K) (N D : Polynomial k) (t : k) :
    (fibreValue N D t).map ι=fibreValue (N.map ι) (D.map ι) (ι t) := by
  by_cases pole : D.eval t=0 <;> simp [fibreValue,eval_map_apply,pole,map_div₀]

/-- All remaining physical cubics have exactly one exceptional target
value: the wholly missing rational fibre. A second failure of simplicity
would force the excluded original-source companion observable. -/
theorem regenerative_unique_exceptional_chart {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    max v.num.natDegree v.denom.natDegree=3 →
    generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q) →
    ∃ b : Option BaseLine, (∀ a : K, a≠0 → fibreValue N D a≠b.map ι) ∧
      ∀ w : Option K, w≠b.map ι → ∃ a : K, a≠0 ∧ fibreValue N D a=w ∧ fibreIndex N D a=1 := by
  classical
  intro v ι N D deg eqn
  obtain ⟨b,c,i,cn,_,form,miss,atZero,sheets⟩ := regenerative_cubic_simple_sheets hr u h P Q unit deg eqn
  have noTriple := (regenerative_cubic_exceptional_fibre hr u h P Q unit deg eqn).2
  refine ⟨b,miss,?_⟩
  intro w other
  by_contra bad
  have w0 : w=fibreValue N D 0 := by by_contra ne; exact bad (sheets w other ne)
  have pure : i=0 := by by_contra ne; exact other (w0.trans (atZero (by omega)))
  change pointFactor v.num v.denom b=C c*X^i at form
  rw [pure,pow_zero,mul_one] at form
  have meet : ∃ a : K, a≠0 ∧ fibreValue N D a=w := by
    by_contra! no
    exact other (at_most_one_missing_fibre ι u (twistedMomentum u h) P Q unit 3 (by decide) deg eqn w (b.map ι) no miss)
  obtain ⟨a,an,val⟩ := meet
  have valid : max N.natDegree D.natDegree=3 := by simpa only [N,D,natDegree_map_eq_of_injective ι.injective] using deg
  have dn : D≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr v.denom_ne_zero
  have cop : IsCoprime N D := v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)
  have red (dz : D.eval a=0) : N.eval a≠0 := by
    intro nz; obtain ⟨f,g,id⟩ := cop; have hh := congrArg (eval a) id; simp [nz,dz] at hh
  let F := pointFactor N D w
  have nz : F≠0 := by
    cases w with
    | none => exact dn
    | some s =>
      intro dead; have id := sub_eq_zero.mp dead
      have dd := natDegree_eq_zero_of_isUnit (cop.symm.isUnit_of_dvd ⟨C s,id.trans (mul_comm _ _)⟩)
      have low := natDegree_C_mul_le s D; rw [←id,dd] at low; omega
  have cap : F.natDegree≤3 := by
    cases w with
    | none => exact (le_max_right _ _).trans valid.le
    | some s => exact (natDegree_sub_le _ _).trans ((max_le_max_left _ (natDegree_C_mul_le _ _)).trans valid.le)
  have root : F.IsRoot a := by
    change (pointFactor N D w).eval a=0
    rw [←val]
    by_cases pole : D.eval a=0 <;> simp [pointFactor,fibreValue,pole]
  have ix := (finite_fibre_index N D a w red root).2
  change fibreIndex N D a=F.rootMultiplicity a at ix
  have lower := (rootMultiplicity_pos nz).mpr root
  have bound : F.rootMultiplicity a≤F.natDegree := by
    simpa using CubicDescentBounds.translated_roots_bound F {a} (F.rootMultiplicity a) (by simp)
  have one : fibreIndex N D a≠1 := fun e => bad ⟨a,an,val,e⟩
  have three : fibreIndex N D a≠3 := noTriple a an
  have two : F.rootMultiplicity a=2 := by omega
  let base := fibreValue v.num v.denom 0
  have bw : base.map ι=w := by
    rw [w0]; simpa only [base,map_zero] using value_base_change ι v.num v.denom 0
  have mapped : (pointFactor v.num v.denom base).map ι=F := by
    change _=pointFactor N D w
    rw [←bw]; cases base <;> simp [pointFactor,N,D,Polynomial.map_sub,Polynomial.map_mul,map_C]
  obtain ⟨s,sn,_,member⟩ := original_companion_observable ι v deg b c cn form a an (by rw [mapped]; exact two)
  apply companion_physical_observable_excluded s sn P Q unit
  have incl : targetPositions u≤generatedOverParameter u (twistedMomentum u h) := by
    apply Subfield.closure_mono; rintro _ (rfl|rfl) <;> simp
  rw [←eqn]
  apply incl
  rw [←target_line_image]; exact ⟨_,member,rfl⟩

/-- Every surviving placement has a ramified physical point. In fact
at least one finite nonzero source point is double. -/
theorem regenerative_has_interior_double {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    max v.num.natDegree v.denom.natDegree=3 →
    generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q) →
    ∃ a : K, a≠0 ∧ fibreIndex N D a=2 := by
  classical
  intro v ι N D deg eqn
  obtain ⟨_,_,_,_,_,_,profiles⟩ := regenerative_missing_profiles hr u h P Q unit deg eqn
  let S := (branchPolynomial N D).roots.toFinset.filter fun a => fibreIndex N D a=2
  have upper : 1<S.card := by
    rcases profiles with ⟨_,inf,n,_⟩|⟨_,n,_⟩
    · change S.card+(if infinityIndex N D=2 then 1 else 0)=2 at n
      rw [inf] at n; norm_num at n; omega
    · change S.card+(if infinityIndex N D=2 then 1 else 0)=4 at n
      split at n <;> omega
  obtain ⟨a,b,ha,hb,ne⟩ := Finset.one_lt_card_iff.mp upper
  by_cases zero : a=0
  · exact ⟨b,fun bz => ne (zero.trans bz.symm),(Finset.mem_filter.mp hb).2⟩
  · exact ⟨a,zero,(Finset.mem_filter.mp ha).2⟩

#print axioms regenerative_unique_exceptional_chart
#print axioms regenerative_has_interior_double
end
end CubicDescentAssembly

-- DescentActualRamifiedMate.lean SHA256 d2d0d63728b6726622d97f5502b084d17b19ac6371987795c54e6608aae78450

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre CubicPrincipalCoefficient
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- The actual regular source germ of a finite double point admits no
finite regular differential mate for its original target coordinate. -/
theorem physical_double_has_no_regular_mate {r a : K} (hr : Transcendental ℚ r) (an : a≠0)
    (u : positionField) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    D.eval a≠0 → fibreIndex N D a=2 →
    ∃ c : SourceGerm K, c.r=r ∧ c.a=a ∧
      ∀ (p : ℕ → PowerSeries K) (j : ℕ), bracket (c.onPositions 0 u) (localOperator 0 p j)≠1 := by
  intro v N D pos finite index
  obtain ⟨s,k,sr,sa,nk,chart⟩ := position_chart_at_point hr an u pos
  obtain ⟨c,φ,cr,ca,ev,constant,power⟩ := s.absorb_point_scale 2 (by decide) k nk
  refine ⟨c,cr.trans sr,ca.trans sa,?_⟩
  rcases chart with ⟨_,H⟩ | ⟨pole,_⟩
  · let w := N.eval a/D.eval a
    have ix : (N-Polynomial.C w*D).rootMultiplicity a=2 := by simpa only [fibreIndex,ite_eq_right finite] using index
    rw [ix] at H
    let z : PowerSeries K := PowerSeries.C w+PowerSeries.X^2
    have germ : meromorphicGerm c.onRegular c.onRegular_injective u=series K z := by
      rw [ev,H,(series K).map_add,φ.map_add,constant,power,(series K).map_add,(series K).map_pow]
    have val : c.onPositions 0 u=seriesEmbedding 0 z := by
      change (fractionGerm c.onRegular c.onRegular_injective 0 u).val=_
      rw [←meromorphicGerm_at,germ,meromorphic_series]
    let f := seriesEmbedding (K:=K) 0
    letI : CharZero (LocalDivision K 0) := charZero_of_injective_ringHom (f:=f.comp PowerSeries.C)
      ((seriesEmbedding_injective 0).comp (PowerSeries.C_injective (R:=K)))
    let dz : PowerSeries K := PowerSeries.C (2:K)*PowerSeries.X
    have deriv : PowerSeries.derivative z=dz := by simp [z,dz,PowerSeries.derivative_pow,map_ofNat] <;> ring
    have dn : dz≠0 := mul_ne_zero ((map_ne_zero_iff _ (PowerSeries.C_injective (R:=K))).mpr (by norm_num)) PowerSeries.X_ne_zero
    intro p j mate
    have jac := localDerivative_on_series (K:=K) 0 z
    rw [deriv] at jac
    have invertible := regular_mate_requires_unit f (seriesEmbedding_injective 0) z dz dn (localDerivative K 0)
      jac p j (by rw [val] at mate; exact mate)
    have residue := invertible.map (PowerSeries.constantCoeff (R:=K))
    have zero : PowerSeries.constantCoeff dz=0 := by simp [dz]
    exact not_isUnit_zero (zero ▸ residue)
  · exact (finite pole).elim

/-- Under any proposed regeneration, choose a single original field
coordinate with finite polynomial target operators and a ramified
physical germ at which that coordinate has no regular differential mate. -/
theorem regenerative_cubic_affine_reduction {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    let v := positionLineEquiv u
    max v.num.natDegree v.denom.natDegree=3 →
    generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q) →
    ∃ (b : Option BaseLine) (c : SourceGerm K) (φ : K → longitudinal →+* LocalDivision K 0)
      (p q : Polynomial (Polynomial K)),
      let z := missingTargetChart u b
      generatedOverParameter z (twistedMomentum z h)=generatedOverParameter (embedChart P) (embedChart Q) ∧
      (∀ t : K, φ t P=p.eval₂ ((finiteScalar t 0).comp targetPolynomial) (localDerivative K 0) ∧
        φ t Q=q.eval₂ ((finiteScalar t 0).comp targetPolynomial) (localDerivative K 0)) ∧
      (let action (o : Polynomial (Polynomial K)) := o.eval₂ (rationalMultiplication.comp targetPolynomial) rationalDerivation.toLinearMap
       action q*action p-action p*action q=1) ∧
      c.r=r ∧ ∀ (f : ℕ → PowerSeries K) (j : ℕ), bracket (c.onPositions 0 z) (localOperator 0 f j)≠1 := by
  classical
  intro v deg eqn
  let ι := baseValue r hr
  let N := v.num.map ι
  let D := v.denom.map ι
  have pos : 0 < max v.num.natDegree v.denom.natDegree := by omega
  obtain ⟨b,miss,sheets⟩ := regenerative_unique_exceptional_chart hr u h P Q unit deg eqn
  obtain ⟨a,an,ix⟩ := regenerative_has_interior_double hr u h P Q unit deg eqn
  obtain ⟨φ,p,q,action,comm⟩ := one_exception_affine_pair hr u h P Q unit b pos sheets eqn
  let z := missingTargetChart u b
  let Z := positionLineEquiv z
  have ez := (missing_target_field u h (regenerative_derivative_ne u h P Q unit eqn) b).trans eqn
  have d := (normalized_target_simple_data hr u b pos sheets).1
  have localData : (Z.denom.map ι).eval a≠0 ∧ fibreIndex (Z.num.map ι) (Z.denom.map ι) a=2 := by
    cases b with
    | none =>
      refine ⟨?_,ix⟩
      change D.eval a≠0
      intro pole; exact miss a an (by simp [fibreValue,pole,D,v,ι])
    | some t =>
      have changeZ : Z=(v-RatFunc.C t)⁻¹ := by
        change positionLineEquiv ((u-positionLineEquiv.symm (RatFunc.C t))⁻¹)=_
        rw [map_inv₀,map_sub,positionLineEquiv.apply_symm_apply]
      have nz : v-RatFunc.C t≠0 := by intro dead; rw [sub_eq_zero.mp dead] at pos; simp at pos
      obtain ⟨l,ln,n,d⟩ := reciprocal_shifted_pair v t nz
      rw [←changeZ] at n d
      have img := miss a an
      change fibreValue N D a≠some (ι t) at img
      obtain ⟨w,old⟩ : ∃ w : K, fibreValue N D a=(if w=0 then none else some (ι t+w⁻¹)) := by
        cases old : fibreValue N D a with
        | none => exact ⟨0,by simp⟩
        | some g =>
          have ne : g-ι t≠0 := fun zero => img (old.trans (congrArg some (sub_eq_zero.mp zero)))
          refine ⟨(g-ι t)⁻¹,?_⟩
          rw [ite_eq_right (inv_ne_zero ne),inv_inv]; congr 1; ring
      have sheet := recentered_sheet_index N D (ι t) (ι l) a w ((map_ne_zero_iff _ ι.injective).mpr ln)
        (v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)) 2 (by decide) old ix
      have trueSheet : fibreValue (Z.num.map ι) (Z.denom.map ι) a=some w ∧
          fibreIndex (Z.num.map ι) (Z.denom.map ι) a=2 := by
        simpa only [n,d,Polynomial.map_mul,Polynomial.map_sub,map_C] using sheet
      exact ⟨fun dead => by simpa [fibreValue,dead] using trueSheet.1,trueSheet.2⟩
  obtain ⟨c,cr,_,bad⟩ := physical_double_has_no_regular_mate hr an z (d.symm ▸ pos) localData.1 localData.2
  exact ⟨b,c,φ,p,q,ez,action,comm,cr,bad⟩

#print axioms physical_double_has_no_regular_mate
#print axioms regenerative_cubic_affine_reduction
end
end CubicDescentAssembly
