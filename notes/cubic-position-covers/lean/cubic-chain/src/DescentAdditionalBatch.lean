-- Generated from the physical fibre and noncyclic covered sources by pack_cyclic.py remaining.
import DescentCyclicBatch
import DescentPhysicalPrimitive
import Mathlib.RingTheory.Polynomial.GaussLemma
import DescentGeometricProfiles
import CubicGlobalPrincipalBudget
import CubicFibreOrders
import Mathlib.Algebra.Polynomial.RingDivision

-- DescentPhysicalPolynomial.lean SHA256 a822ba5756b8c90a451033c99e974520e31e47086ab2ab481fa29fcc5247ade2

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance.Chart
open scoped nonZeroDivisors
noncomputable section
attribute [-instance] positionFieldComm

private abbrev CoeffRing := Polynomial ℚ
private abbrev toBase := algebraMap CoeffRing BaseLine
private abbrev evalPhysical : Polynomial BaseLine →+* SourceLine :=
  eval₂RingHom RatFunc.C RatFunc.X⁻¹

/-- Clear the common denominator, then remove the content of the integral
coefficient polynomial. The primitive part still has zero constant term. -/
theorem primitive_parameter_multiple (H : Polynomial BaseLine) (hn : H ≠ 0) (hz : H.coeff 0=0) :
    ∃ (G : Polynomial CoeffRing) (a b : BaseLine), G.IsPrimitive ∧ G.coeff 0=0 ∧ a≠0 ∧ b≠0 ∧
      C a*G.map toBase=C b*H := by
  let T := IsLocalization.integerNormalization CoeffRing⁰ H
  obtain ⟨b,bn,hb⟩ := IsLocalization.integerNormalization_spec CoeffRing⁰ H
  have bn' : toBase b ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp bn)
  rw [Algebra.smul_def,Polynomial.algebraMap_apply] at hb
  change T.map toBase=C (toBase b)*H at hb
  have tn : T ≠ 0 := fun dead => (mul_ne_zero (C_ne_zero.mpr bn') hn)
    (hb.symm.trans (dead ▸ Polynomial.map_zero _))
  have cn : toBase T.content ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr
    (fun dead => tn (content_eq_zero_iff.mp dead))
  have eqn : C (toBase T.content)*T.primPart.map toBase=C (toBase b)*H := by
    calc
      _ = (C T.content*T.primPart).map toBase := by rw [Polynomial.map_mul,map_C]
      _ = T.map toBase := congrArg (Polynomial.map toBase) T.eq_C_content_mul_primPart.symm
      _ = _ := hb
  have row := congrArg (fun F : Polynomial BaseLine => F.coeff 0) eqn
  simp only [coeff_C_mul,coeff_map,hz,mul_zero] at row
  have zero := (mul_eq_zero.mp row).resolve_left cn
  exact ⟨_,_,_,T.isPrimitive_primPart,
    (map_eq_zero_iff toBase (RatFunc.algebraMap_injective ℚ)).mp zero,cn,bn',eqn⟩

private theorem physical_realization (G : Polynomial CoeffRing) :
    physicalLine (physicalPolynomial G)=evalPhysical (G.map toBase) := by
  let f := physicalLine.comp physicalPolynomial
  let g := evalPhysical.comp (Polynomial.mapRingHom toBase)
  have eqn : f=g := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [f,g,evalPhysical,physicalPolynomial]
      exact physical_base_polynomial a
    · simpa [f,g,evalPhysical,physicalPolynomial] using physical_x_parameter
  exact DFunLike.congr_fun eqn G

private theorem regular_base_mem (P Q : longitudinal) (b : BaseLine) :
    embedLine (RatFunc.C b) ∈ generatedOverParameter (embedChart P) (embedChart Q) := by
  let F := (generatedOverParameter (embedChart P) (embedChart Q)).comap embedLine
  have inc : Subfield.closure ({RatFunc.C (RatFunc.X : BaseLine),0} : Set SourceLine) ≤ F := by
    apply Subfield.closure_le.mpr
    rintro s (rfl|rfl)
    · change embedLine (RatFunc.C (RatFunc.X : BaseLine)) ∈ generatedOverParameter (embedChart P) (embedChart Q)
      rw [embedLine_base]
      exact Subfield.subset_closure (by simp)
    · exact F.zero_mem
  rw [target_line_field] at inc
  exact inc ((IntermediateField.adjoin BaseLine ({0} : Set SourceLine)).algebraMap_mem b)

/-- An arbitrary nonconstant polynomial in physical x with rational
parameter coefficients is excluded from the regular pair division field. -/
theorem physical_polynomial_excluded (H : Polynomial BaseLine) (degree : 0 < H.natDegree)
    (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    embedLine (H.eval₂ RatFunc.C (RatFunc.X⁻¹ : SourceLine)) ∉
      generatedOverParameter (embedChart P) (embedChart Q) := by
  intro member
  let B := generatedOverParameter (embedChart P) (embedChart Q)
  let F := H-C (H.coeff 0)
  have fn : F ≠ 0 := by
    intro zero
    have he := sub_eq_zero.mp zero
    have bound := congrArg natDegree he
    simp only [natDegree_C] at bound
    omega
  have f0 : F.coeff 0=0 := by simp [F]
  obtain ⟨G,a,b,prim,gz,an,_,eqn⟩ := primitive_parameter_multiple F fn f0
  have fm : embedLine (evalPhysical F) ∈ B := by
    change embedLine (evalPhysical (H-C (H.coeff 0))) ∈ B
    rw [map_sub,map_sub]
    have cm : embedLine (RatFunc.C (H.coeff 0)) ∈ B := regular_base_mem P Q (H.coeff 0)
    simpa [evalPhysical] using B.sub_mem member cm
  have e := congrArg evalPhysical eqn
  rw [map_mul,map_mul] at e
  have onC (z : BaseLine) : evalPhysical (C z)=RatFunc.C z := eval₂_C ..
  rw [onC,onC] at e
  have an' := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr an
  have solved : evalPhysical (G.map toBase)= (RatFunc.C a)⁻¹*(RatFunc.C b*evalPhysical F) := by
    rw [← e,← mul_assoc,inv_mul_cancel₀ an',one_mul]
  apply primitive_physical_polynomial_excluded G prim gz P Q unit
  rw [← physicalLine_chart,physical_realization,solved,map_mul,map_inv₀,map_mul]
  exact B.mul_mem (B.inv_mem (regular_base_mem P Q a)) (B.mul_mem (regular_base_mem P Q b) fm)

#print axioms primitive_parameter_multiple
#print axioms physical_polynomial_excluded
end
end CubicDescentAssembly

-- DescentPhysicalFibre.lean SHA256 6825f59478f5915538ca66713a3ba1d214e6d8c5ebddc836075c7d22d89b5b61

namespace CubicDescentAssembly
open Polynomial CubicRamification
open CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm
variable {k : Type*} [Field k] [CharZero k]

private theorem full_zero_fibre (T : Polynomial k) (d : ℕ) (pos : 0<d)
    (cap : T.natDegree ≤ d) (index : T.rootMultiplicity 0=d) :
    ∃ l : k, l ≠ 0 ∧ T=C l*X^d := by
  have nz : T ≠ 0 := by intro dead; simp [dead] at index; omega
  obtain ⟨G,fac,_⟩ := T.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nz 0
  rw [index,map_zero,sub_zero] at fac
  have gn : G ≠ 0 := fun h => nz (fac.trans (by simp [h]))
  have deg := congrArg natDegree fac
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) gn,natDegree_X_pow] at deg
  have c := eq_C_of_natDegree_eq_zero (show G.natDegree=0 by omega)
  exact ⟨_,fun dead => gn (c.trans (by simp [dead])),
    fac.trans ((congrArg (fun g => X^d*g) c).trans (mul_comm _ _))⟩

private theorem source_zero_fibre (N D : Polynomial k) (d : ℕ) (pos : 0<d)
    (degree : max N.natDegree D.natDegree=d) (index : fibreIndex N D 0=d) :
    ∃ a b l : k, l ≠ 0 ∧ C a*N+C b*D=C l*X^d := by
  by_cases pole : D.eval 0=0
  · have e : D.rootMultiplicity 0=d := by simpa [fibreIndex,pole] using index
    obtain ⟨l,ln,eqn⟩ := full_zero_fibre D d pos ((le_max_right _ _).trans_eq degree) e
    exact ⟨0,1,l,ln,by simpa using eqn⟩
  · let w := N.eval 0/D.eval 0
    have e : (N-C w*D).rootMultiplicity 0=d := by simpa [fibreIndex,pole,w] using index
    have cap := (natDegree_sub_le N (C w*D)).trans
      ((max_le_max_left _ (natDegree_C_mul_le w D)).trans_eq degree)
    obtain ⟨l,ln,eqn⟩ := full_zero_fibre _ d pos cap e
    exact ⟨1,-w,l,ln,by simpa only [map_one,one_mul,map_neg,neg_mul,← sub_eq_add_neg] using eqn⟩

/-- A totally ramified fibre at source zero supplies a nonconstant polynomial
in the physical x=1/t in the original position field. Works in any degree. -/
theorem zero_fibre_physical_polynomial (v : RatFunc k) (d : ℕ) (pos : 0<d)
    (degree : max v.num.natDegree v.denom.natDegree=d) (index : fibreIndex v.num v.denom 0=d) :
    ∃ H : Polynomial k, 0<H.natDegree ∧ H.eval₂ RatFunc.C (RatFunc.X⁻¹ : RatFunc k) ∈ positionSpan v := by
  obtain ⟨a,b,l,ln,fibre⟩ := source_zero_fibre v.num v.denom d pos degree index
  let A := algebraMap (Polynomial k) (RatFunc k)
  have one (T : Polynomial k) (cap : T.natDegree ≤ d) (live : T.coeff 0 ≠ 0)
      (mem : A T/A (C a*v.num+C b*v.denom) ∈ positionSpan v) :
      ∃ H : Polynomial k, 0<H.natDegree ∧ H.eval₂ RatFunc.C (RatFunc.X⁻¹ : RatFunc k) ∈ positionSpan v := by
    let z : RatFunc k := RatFunc.X
    have zn : z ≠ 0 := RatFunc.X_ne_zero
    letI : Invertible z := invertibleOfNonzero zn
    have refl := eval₂_reflect_mul_pow RatFunc.C z d T cap
    rw [invOf_eq_inv] at refl
    change (reflect d T).eval₂ RatFunc.C z⁻¹*z^d=aeval (R := k) (RatFunc.X : RatFunc k) T at refl
    rw [RatFunc.aeval_X_left_eq_algebraMap] at refl
    have top : (reflect d T).coeff d ≠ 0 := by simpa [coeff_reflect,revAt_le (le_refl d)] using live
    refine ⟨reflect d T,pos.trans_le (le_natDegree_of_ne_zero top),?_⟩
    have ln' := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr ln
    have computed : A (C a*v.num+C b*v.denom)=RatFunc.C l*z^d := by
      rw [fibre,map_mul,map_pow]
      rfl
    rw [computed] at mem
    have prod := (positionSpan v).mul_mem mem ((positionSpan v).algebraMap_mem l)
    change A T/(RatFunc.C l*z^d)*RatFunc.C l ∈ positionSpan v at prod
    have id : A T/(RatFunc.C l*z^d)*RatFunc.C l=(reflect d T).eval₂ RatFunc.C z⁻¹ := by
      change (reflect d T).eval₂ RatFunc.C z⁻¹*z^d=A T at refl
      rw [← refl]
      field_simp
    exact id ▸ prod
  by_cases dn : v.denom.coeff 0 ≠ 0
  · apply one v.denom ((le_max_right _ _).trans_eq degree) dn
    simpa only [map_zero,zero_mul,map_one,one_mul,zero_add] using pencil_ratio_mem v 0 1 a b
  · have nn : v.num.coeff 0 ≠ 0 := by
      intro dead
      obtain ⟨s,t,eqn⟩ := v.isCoprime_num_denom
      have val := congrArg (eval (0 : k)) eqn
      simp [← coeff_zero_eq_eval_zero,dead,not_ne_iff.mp dn] at val
    apply one v.num ((le_max_left _ _).trans_eq degree) nn
    simpa only [map_one,one_mul,map_zero,zero_mul,add_zero] using pencil_ratio_mem v 1 0 a b

/-- A full fibre on t=0 alone is excluded for every twist and in every
positive degree. The second generator of the proposed field is arbitrary. -/
theorem totally_ramified_zero_no_regeneration (u : positionField) (V : Ambient) (d : ℕ) (pos : 0<d)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=d)
    (index : fibreIndex (positionLineEquiv u).num (positionLineEquiv u).denom 0=d) :
    generatedOverParameter u V ≠ generatedOverParameter (embedChart P) (embedChart Q) := by
  intro eqn
  obtain ⟨H,hdeg,hm⟩ := zero_fibre_physical_polynomial (positionLineEquiv u) d pos degree index
  have mem : embedLine (H.eval₂ RatFunc.C RatFunc.X⁻¹) ∈ targetPositions u := by
    rw [← target_line_image]
    exact ⟨_,hm,rfl⟩
  have inc : targetPositions u ≤ generatedOverParameter u V := by
    apply Subfield.closure_mono
    rintro z (rfl|rfl) <;> simp
  exact physical_polynomial_excluded H hdeg P Q unit (eqn ▸ inc mem)

#print axioms zero_fibre_physical_polynomial
#print axioms totally_ramified_zero_no_regeneration
end
end CubicDescentAssembly

-- DescentMissingFibre.lean SHA256 d1038015a4fa18a5863543a39810a2090a374c8a0f23139c4448c14d26ccd72f

namespace CubicDescentAssembly
open Polynomial CubicRamification CubicComponentBalance
open CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm
variable {k K : Type*} [Field k] [Field K] [CharZero K] [IsAlgClosed K]

private theorem single_zero_support (F : Polynomial K) (nz : F ≠ 0)
    (only : ∀ a ∈ F.roots, 0=a) :
    F=C F.leadingCoeff*X^F.natDegree := by
  classical
  have count := Multiset.count_eq_card.mpr only
  rw [count_roots,IsAlgClosed.card_roots_eq_natDegree] at count
  obtain ⟨G,fac,_⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nz 0
  rw [count,map_zero,sub_zero] at fac
  have gn : G ≠ 0 := fun z => nz (fac.trans (by simp [z]))
  have deg := congrArg natDegree fac
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) gn,natDegree_X_pow] at deg
  have gz : G.natDegree=0 := by omega
  have c : G=C G.leadingCoeff := by simpa only [leadingCoeff,gz] using eq_C_of_natDegree_eq_zero gz
  have lead := congrArg leadingCoeff fac
  simp only [leadingCoeff_mul,leadingCoeff_X_pow,one_mul] at lead
  exact fac.trans ((congrArg (fun g => X^F.natDegree*g) (c.trans (congrArg C lead.symm))).trans (mul_comm _ _))

private theorem endpoints_live (v : RatFunc k) (d : ℕ) (pos : 0<d)
    (degree : max v.num.natDegree v.denom.natDegree=d) :
    (v.num.coeff 0≠0 ∨ v.denom.coeff 0≠0) ∧ (v.num.coeff d≠0 ∨ v.denom.coeff d≠0) := by
  constructor
  · by_contra! dead
    obtain ⟨s,t,eqn⟩ := v.isCoprime_num_denom
    have val := congrArg (eval (0 : k)) eqn
    simp only [eval_add,eval_mul,← coeff_zero_eq_eval_zero,dead.1,dead.2,mul_zero,add_zero,eval_one] at val
    exact zero_ne_one val
  · rcases le_total v.num.natDegree v.denom.natDegree with led|len
    · rw [max_eq_right led] at degree
      exact Or.inr (by rw [← degree,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr v.denom_ne_zero)
    · rw [max_eq_left len] at degree
      have nn : v.num ≠ 0 := by intro zero; rw [zero,natDegree_zero] at degree; omega
      exact Or.inl (by rw [← degree,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nn)

/-- A geometric target value missed on the chart is rational over the original
base. Its original fibre polynomial is a single monomial. Thus its multiplicities
at source zero and infinity are i and d-i, including either empty endpoint. -/
theorem missing_fibre_descends_monomial (ι : k →+* K) (v : RatFunc k) (d : ℕ) (pos : 0<d)
    (degree : max v.num.natDegree v.denom.natDegree=d) (b : Option K)
    (miss : ∀ a : K, a≠0 → fibreValue (v.num.map ι) (v.denom.map ι) a≠b) :
    ∃ t : Option k, t.map ι=b ∧ ∃ (l : k) (i : ℕ), l≠0 ∧ i≤d ∧
      pointFactor v.num v.denom t=C l*X^i := by
  classical
  let N := v.num.map ι
  let D := v.denom.map ι
  let F := pointFactor N D b
  have dg : max N.natDegree D.natDegree=d := by simpa only [N,D,natDegree_map_eq_of_injective ι.injective] using degree
  have dn : D≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr v.denom_ne_zero
  have cop : IsCoprime N D := v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)
  have nc (w : K) : N-C w*D≠0 := by
    intro zero
    have eqn := sub_eq_zero.mp zero
    have cd := natDegree_eq_zero_of_isUnit (cop.symm.isUnit_of_dvd ⟨C w,eqn.trans (mul_comm _ _)⟩)
    have le := natDegree_C_mul_le w D
    rw [← eqn,cd] at le
    omega
  have red (s : K) (den : D.eval s=0) : N.eval s≠0 := by
    intro num
    obtain ⟨p,q,eqn⟩ := cop
    have val := congrArg (eval s) eqn
    simp [num,den] at val
  have fn : F≠0 := by cases b with | none => exact dn | some w => exact nc w
  have cap : F.natDegree ≤ d := by
    cases b with
    | none => exact (le_max_right _ _).trans_eq dg
    | some w =>
      exact (natDegree_sub_le N (C w*D)).trans ((max_le_max_left _ (natDegree_C_mul_le w D)).trans_eq dg)
  have geom := single_zero_support F fn (by
    intro a ha
    by_contra ne
    exact miss a (Ne.symm ne) (finite_fibre_index N D a b (red a) ((mem_roots fn).mp ha)).1)
  obtain ⟨t,tb⟩ : ∃ t : Option k, t.map ι=b := by
    cases b with
    | none => exact ⟨none,rfl⟩
    | some w =>
      let i := F.natDegree
      have ends := endpoints_live v d pos degree
      obtain ⟨j,ji,live⟩ : ∃ j, j≠i ∧ (v.num.coeff j≠0 ∨ v.denom.coeff j≠0) := by
        by_cases at0 : i=0
        · exact ⟨d,by omega,ends.2⟩
        · exact ⟨0,Ne.symm at0,ends.1⟩
      have row := congrArg (fun p : Polynomial K => p.coeff j) geom
      change (N-C w*D).coeff j=(C F.leadingCoeff*X^i).coeff j at row
      simp only [N,D,coeff_sub,coeff_C_mul,coeff_map,coeff_X_pow,ite_eq_right ji,mul_zero] at row
      have eqn := sub_eq_zero.mp row
      have dne : v.denom.coeff j≠0 := by
        intro dead
        have nzero : ι (v.num.coeff j)=0 := by simpa [dead] using eqn
        exact (live.resolve_right (fun no => no dead)) (ι.injective (nzero.trans (map_zero ι).symm))
      have nz := (map_ne_zero_iff ι ι.injective).mpr dne
      refine ⟨some (v.num.coeff j/v.denom.coeff j),?_⟩
      exact congrArg some (by rw [map_div₀]; exact (div_eq_iff nz).mpr eqn)
  let T := pointFactor v.num v.denom t
  have mapped : T.map ι=F := by
    change (pointFactor v.num v.denom t).map ι=pointFactor N D b
    rw [← tb]
    cases t <;> simp [pointFactor,Polynomial.map_sub,Polynomial.map_mul,map_C,N,D]
  have tn : T≠0 := fun dead => fn (mapped.symm.trans (dead ▸ Polynomial.map_zero _))
  refine ⟨t,tb,T.leadingCoeff,F.natDegree,leadingCoeff_ne_zero.mpr tn,cap,?_⟩
  apply Polynomial.map_injective _ ι.injective
  change T.map ι=(C T.leadingCoeff*X^F.natDegree).map ι
  rw [Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,← leadingCoeff_map_of_injective ι.injective,mapped]
  exact geom

#print axioms missing_fibre_descends_monomial
end
end CubicDescentAssembly

-- DescentDoubleRows.lean SHA256 fca96545aa10c23e754d0c8484ae1447e30d0d18ca565860db12051fd0a78179

namespace CubicDescentAssembly
open Polynomial CubicRamification
open CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K]

def markedFactor : Option K → Polynomial K
  | none => 1
  | some b => X-C b

private def rowPays (R : Polynomial K) (j : ℕ) : Option K → Prop
  | none => j+R.natDegree ≤ 2*j
  | some b => j ≤ R.rootMultiplicity b

/-- The budget of a projective principal coefficient is exhausted by two
distinct double branch values. Its shape is unique up to its leading scalar. -/
theorem two_double_polynomial_shape (R : Polynomial K) (rn : R ≠ 0) (j : ℕ)
    (degree : R.natDegree ≤ 2*j) (a b : Option K) (different : a≠b)
    (left : rowPays R j a) (right : rowPays R j b) :
    R=C R.leadingCoeff*((markedFactor a)^j*(markedFactor b)^j) := by
  have one (c : K) (d : R.natDegree ≤ j) (cost : j≤R.rootMultiplicity c) :
      R=C R.leadingCoeff*(X-C c)^j :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C c).pow j)
      ((le_rootMultiplicity_iff rn).mp cost) (by simpa using d)
  cases a with
  | none =>
    cases b with
    | none => exact (different rfl).elim
    | some y =>
      change j+R.natDegree ≤ 2*j at left
      simpa [markedFactor] using one y (by omega) right
  | some x =>
    cases b with
    | none =>
      change j+R.natDegree ≤ 2*j at right
      simpa [markedFactor] using one x (by omega) left
    | some y =>
      have ne : x≠y := fun e => different (congrArg some e)
      have cop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne ne).isUnit
      have dvd := (cop.pow (m := j) (n := j)).mul_dvd ((le_rootMultiplicity_iff rn).mp left)
        ((le_rootMultiplicity_iff rn).mp right)
      apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
        (((monic_X_sub_C x).pow j).mul ((monic_X_sub_C y).pow j)) dvd
      rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _))]
      simpa [two_mul] using degree

/-- This fixed shape is forced for the actual rational principal coefficient
of every nonzero chart-regular row in a covered position model. -/
theorem covered_double_row_shape [CharZero K] [IsAlgClosed K]
    {r : K} (hr : Transcendental ℚ r) (u h : positionField) (hn : positionDerivative u≠0)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h))
    (L : longitudinal) (nz : L≠0) (row : Polynomial (targetPositions u))
    (rep : embedChart L = ∑ i ∈ Finset.range (row.natDegree+1), (row.coeff i : Ambient)*(twistedMomentum u h)^i)
    (target : embedChart L ∈ generatedOverParameter u (twistedMomentum u h))
    (s t : K) (sn : s≠0) (tn : t≠0) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    ∀ deg : 0 < max v.num.natDegree v.denom.natDegree,
    (∀ b : K, ∃ a : K, a≠0 ∧ D.eval a≠0 ∧ N.eval a / D.eval a=b) →
    (∃ a : K, a≠0 ∧ D.eval a=0) →
    fibreValue N D s ≠ fibreValue N D t → fibreIndex N D s=2 → fibreIndex N D t=2 →
    ∃ F : RatFunc BaseLine, F≠0 ∧
      placeTarget u (position_transcendental u deg) F =
        positionLineEquiv (Subfield.inclusion (targetPositions_le u.property) row.leadingCoeff) ∧
      F.denom.natDegree=0 ∧
      F.num.map ι=C (F.num.map ι).leadingCoeff *
        ((markedFactor (fibreValue N D s))^row.natDegree*(markedFactor (fibreValue N D t))^row.natDegree) := by
  intro v ι N D deg covered pole ne isDouble itDouble
  obtain ⟨F,fn,top,den,bound,cost⟩ := global_principal_budget hr u h hn P Q unit p q L nz row rep target deg covered pole
  let R := F.num.map ι
  have live : R≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr (RatFunc.num_ne_zero fn)
  have rd : R.natDegree=F.num.natDegree := natDegree_map_eq_of_injective ι.injective _
  have pays (a : K) (an : a≠0) (idx : fibreIndex N D a=2) : rowPays R row.natDegree (fibreValue N D a) := by
    have prime : Nat.Prime (fibreIndex N D a) := idx ▸ (by decide : Nat.Prime 2)
    obtain ⟨k,finite,atInf,double,_⟩ := cost a an (fibreIndex N D a) prime
      (fun da => ite_eq_left da) (fun da => ite_eq_right da)
    have need := double idx
    by_cases da : D.eval a=0
    · have pay := atInf da
      simp only [fibreValue,ite_eq_left da,rowPays,rd]
      omega
    · simp only [fibreValue,ite_eq_right da,rowPays]
      exact need.trans_eq (finite da)
  exact ⟨F,fn,top,den,two_double_polynomial_shape R live row.natDegree (rd.trans_le bound)
    _ _ ne (pays s sn isDouble) (pays t tn itDouble)⟩

#print axioms two_double_polynomial_shape
#print axioms covered_double_row_shape
end
end CubicDescentAssembly

-- DescentCoveredTriple.lean SHA256 fa9821514b265b7cffe4d8e1e222eca5b5dc88f4dd1690182c8137be366b1c82

namespace CubicDescentAssembly
open Polynomial
noncomputable section
variable {k K : Type*} [Field k] [Field K] [CharZero K]

/-- In the pencil with doubles at zero and infinity, comparison with its
geometric triple fibre forces the two companion coordinates into ratio 9:1.
The triple itself is rational, with coordinate three times the pole companion. -/
theorem covered_triple_companions (ι : k →+* K) (a b : k) (p q l z : K)
    (ln : l ≠ 0) (zn : z ≠ 0)
    (fibre : C p*(X^2*(X-C (ι a))) + C q*(X-C (ι b))=C l*(X-C z)^3) :
    a=9*b ∧ z=3*ι b := by
  have e : C p*X^3+C (-p*ι a)*X^2+C q*X+C (-q*ι b)=
      C l*X^3+C (-3*l*z)*X^2+C (3*l*z^2)*X+C (-l*z^3) := by
    simp only [map_mul,map_neg,map_ofNat,map_pow]
    linear_combination fibre
  have get (i : ℕ) := congrArg (fun F : Polynomial K => F.coeff i) e
  have h0 := get 0
  have h1 := get 1
  have h2 := get 2
  have h3 := get 3
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have az : ι a=3*z := by
    apply mul_left_cancel₀ ln
    linear_combination h2-(ι a)*h3
  have bz : z=3*ι b := by
    apply mul_left_cancel₀ (mul_ne_zero ln (pow_ne_zero 2 zn))
    linear_combination -h0+(ι b)*h1
  refine ⟨ι.injective ?_,bz⟩
  rw [map_mul,map_ofNat,az,bz]
  ring

end
section
variable {k : Type*} [Field k] [CharZero k]

/-- The forced normalized observable is already in the original target
field when the two indicated polynomials are its endpoint fibres. -/
theorem covered_triple_observable_mem (v : RatFunc k) (a b c d l m B : k)
    (ln : l ≠ 0) (mn : m ≠ 0) (bn : B≠0)
    (zero : C a*v.num+C b*v.denom=C l*(X^2*(X-C (9*B))))
    (inf : C c*v.num+C d*v.denom=C m*(X-C B)) :
    let s := RatFunc.X / RatFunc.C B
    s^2*(s-9)/(s-1) ∈ positionSpan v := by
  intro s
  have ratio := pencil_ratio_mem v a b c d
  dsimp only at ratio
  rw [zero,inf] at ratio
  let S := positionSpan v
  have mem := S.div_mem (S.mul_mem ratio (S.algebraMap_mem m))
    (S.mul_mem (S.algebraMap_mem l) (S.pow_mem (S.algebraMap_mem B) 2))
  have lz := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr ln
  have mz := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr mn
  have bz := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr bn
  have sep : (RatFunc.X : RatFunc k)-RatFunc.C B≠0 := sub_ne_zero.mpr
    (fun e => RatFunc.transcendental_X (e ▸ isAlgebraic_algebraMap (R := k) B))
  simp only [map_mul,map_sub,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_ofNat] at mem
  change RatFunc.C l*(RatFunc.X^2*(RatFunc.X-9*RatFunc.C B))/(RatFunc.C m*(RatFunc.X-RatFunc.C B))*
    RatFunc.C m/(RatFunc.C l*RatFunc.C B^2) ∈ S at mem
  convert mem using 1
  dsimp [s]
  field_simp
  <;> ring

end
#print axioms covered_triple_companions
#print axioms covered_triple_observable_mem
end CubicDescentAssembly
