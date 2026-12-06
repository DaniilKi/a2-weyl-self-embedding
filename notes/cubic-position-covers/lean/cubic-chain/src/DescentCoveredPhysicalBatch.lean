-- Physical component contact and complete covered cubic exclusion.
import DescentSplitOrders
import DescentSplitPhysicalBatch
import DescentPhysicalOreBatch

-- DescentCoveredOrderComparison.lean SHA256 86da8f866e63f3343131d3f83561e9e2402be5a63fd0867634802ffc477fd20f

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Away from a unit, subtracting a nonzero constant from a fraction
takes the smaller homogeneous order. At a unit the supplied first-order
contact bound limits each exceptional factor to one extra zero. -/
theorem covered_observable_orders (a b : K) (N D : K[X]) (nn : N≠0) (dn : D≠0)
    (adj : fractionOrder a N D+1=fractionOrder b N D)
    (contact : ∀ t, (t=a ∨ t=b) → N.rootMultiplicity t=D.rootMultiplicity t →
      ∀ k, (k=1 ∨ k=9) → (N-C k*D).rootMultiplicity t≤N.rootMultiplicity t+1) :
    N^2*(N-C 9*D)≠0 ∧ D^2*(N-C 1*D)≠0 ∧
    fractionOrder a (N^2*(N-C 9*D)) (D^2*(N-C 1*D)) ≠
      fractionOrder b (N^2*(N-C 9*D)) (D^2*(N-C 1*D)) := by
  classical
  have nz (k : K) (kn : k≠0) := mul_ne_zero (C_ne_zero.mpr kn) dn
  have scaled (k : K) (kn : k≠0) (t : K) :
      (C k*D).rootMultiplicity t=D.rootMultiplicity t := by
    rw [rootMultiplicity_mul (nz k kn),rootMultiplicity_C,zero_add]
  have live (k : K) (kn : k≠0) : N-C k*D≠0 := by
    intro e
    unfold fractionOrder at adj
    simp only [sub_eq_zero.mp e,scaled k kn] at adj
    omega
  have num := mul_ne_zero (pow_ne_zero 2 nn) (live 9 (by norm_num))
  have den := mul_ne_zero (pow_ne_zero 2 dn) (live 1 one_ne_zero)
  have sq (p : K[X]) (pn : p≠0) (t : K) : (p^2).rootMultiplicity t=2*p.rootMultiplicity t := by
    rw [pow_two,rootMultiplicity_mul (mul_ne_zero pn pn)]; omega
  have story (t : K) (ht : t=a ∨ t=b) :
      let j := fractionOrder t N D
      let q := fractionOrder t (N^2*(N-C 9*D)) (D^2*(N-C 1*D))
      (j≠0 → q=2*j) ∧ (j=0 → -1≤q ∧ q≤1) := by
    have rule (k : K) (kn : k≠0) := order_linear_difference t N (C k*D) nn (nz k kn) (live k kn)
    have h1 := rule 1 one_ne_zero
    have h9 := rule 9 (by norm_num)
    rw [scaled 1 one_ne_zero] at h1
    rw [scaled 9 (by norm_num)] at h9
    have bound1 := fun eqn => contact t ht eqn 1 (by simp)
    have bound9 := fun eqn => contact t ht eqn 9 (by simp)
    simp only [fractionOrder,rootMultiplicity_mul num,rootMultiplicity_mul den,sq N nn,sq D dn]
    constructor
    · intro h
      have ne : N.rootMultiplicity t≠D.rootMultiplicity t := by omega
      rw [h1.2 ne,h9.2 ne]; omega
    · intro eqn
      have e : N.rootMultiplicity t=D.rootMultiplicity t := by omega
      have := bound1 e; have := bound9 e
      omega
  have ha := story a (by simp)
  have hb := story b (by simp)
  exact ⟨num,den,by dsimp only at ha hb; omega⟩

#print axioms covered_observable_orders
end
end CubicDescentAssembly

-- DescentCoveredTransversality.lean SHA256 435d98a435d51d80cfc23470931f1b3393a4a9c18110cf01d62002c71fa29447

namespace CubicDescentAssembly.ScaledPosition
open Polynomial CubicComponentBalance CubicComponentBalance.Chart
noncomputable section
local instance : CharZero BasePolys := charZero_of_injective_ringHom (MvPolynomial.C_injective (R:=ℚ) (σ:=Fin 1))
local instance : CharZero LineField := charZero_of_injective_algebraMap (IsFractionRing.injective BasePolys LineField)

private abbrev coeQ := Rat.castHom LineField
private abbrev pull (p : Polynomial ℚ) := (p.map coeQ).comp (parameter lineQ)

private theorem base_zero (p : Polynomial ℚ) : (p.map coeQ).eval 0=coeQ (p.eval 0) := by
  simpa only [map_zero] using (eval_map_apply (p:=p) (f:=coeQ) 0)

private theorem generic_q (t : ℚ) : lineQ≠coeQ t := by
  have tr : Transcendental ℚ lineQ :=
    (transcendental_algebraMap_iff (IsFractionRing.injective BasePolys LineField)).2
      (MvPolynomial.transcendental_X ℚ (0 : Fin 1))
  intro eqn
  apply tr
  rw [eqn]
  exact isAlgebraic_algebraMap t

private theorem q_nonzero : lineQ≠0 := by simpa using generic_q 0

private theorem secondary_parameter : (parameter lineQ).eval (2/(3*lineQ))=0 := by
  have m : 3*lineQ*(2/(3*lineQ))=2 := by field_simp [q_nonzero]
  simp [parameter,m]

private theorem pull_zero (p : Polynomial ℚ) : (pull p).eval 0=coeQ (p.eval 0) := by
  simp [pull,eval_comp,parameter,base_zero]

private theorem pull_secondary (p : Polynomial ℚ) :
    (pull p).eval (2/(3*lineQ))=coeQ (p.eval 0) := by
  simp only [pull,eval_comp,secondary_parameter,base_zero]

/-- The first nonconstant coefficient at x=0 detects first-order
contact with each nonzero rational level, even for a simple scalar pole. -/
theorem other_factor_contact (n d : Polynomial ℚ) (c : ℚ) (nz : n.eval 0≠0) (cn : c≠0) :
    let T := otherFactor lineQ * pull d-C (coeQ c)*pull n
    T≠0 ∧ T.rootMultiplicity 0≤1 := by
  intro T
  by_cases hit : T.eval 0=0
  · have value : 2*coeQ (d.eval 0)-coeQ c*coeQ (n.eval 0)=0 := by
      simpa only [T,eval_sub,eval_mul,eval_C,pull_zero,otherFactor,eval_ofNat,eval_X,mul_zero,sub_zero] using hit
    have dn : d.eval 0≠0 := by
      intro z; rw [z,map_zero,mul_zero,zero_sub,neg_eq_zero] at value
      exact mul_ne_zero ((map_ne_zero_iff _ coeQ.injective).mpr cn) ((map_ne_zero_iff _ coeQ.injective).mpr nz) value
    have slope : T.derivative.eval 0= -(3*lineQ)*coeQ (d.eval 0)+4*coeQ (d.derivative.eval 0)-
        2*coeQ c*coeQ (n.derivative.eval 0) := by
      simp [T,pull,otherFactor,parameter,derivative_comp,derivative_map,eval_comp,base_zero]; ring
    have transverse : ¬ T.derivative.IsRoot 0 := by
      intro zero
      change T.derivative.eval 0=0 at zero
      rw [slope] at zero
      apply generic_q ((4*d.derivative.eval 0-2*c*n.derivative.eval 0)/(3*d.eval 0))
      rw [map_div₀,eq_div_iff]
      · simp only [map_sub,map_mul,map_ofNat]; linear_combination -zero
      · exact (map_ne_zero_iff _ coeQ.injective).mpr (mul_ne_zero (by norm_num : (3:ℚ)≠0) dn)
    have tn : T≠0 := fun z => transverse (by simp [z,IsRoot])
    exact ⟨tn,by by_contra! high; exact transverse ((one_lt_rootMultiplicity_iff_isRoot tn).mp high).2⟩
  · exact ⟨fun z => hit (by simp [z]),by rw [rootMultiplicity_eq_zero hit]; decide⟩

/-- For the reduced original base scalar B, contact with any nonzero
rational level costs at most one extra order on either physical component. -/
theorem physical_scale_contact (B : BaseLine) (c : ℚ) (cn : c≠0)
    (t : LineField) (mark : t=0 ∨ t=2/(3*lineQ)) :
    let N := onLine (inParameter B.denom)
    let D := onLine (x*inParameter B.num)
    (N-C (coeQ c)*D).rootMultiplicity t≤N.rootMultiplicity t+1 := by
  intro N D
  let p := B.num
  let d := B.denom
  have cop : IsCoprime p d := B.isCoprime_num_denom
  have reduced (dz : d.eval 0=0) : p.eval 0≠0 := by
    intro pz
    obtain ⟨u,v,rel⟩ := cop
    have h := congrArg (eval (0:ℚ)) rel
    simp [pz,dz] at h
  have nn : pull d≠0 := by
    change (d.map coeQ).comp (parameter lineQ)≠0
    rw [←parameter_image]; exact parameter_live d B.denom_ne_zero
  have hN : N=pull d := parameter_image d
  have hD : D=X*pull p := by change onLine (x*inParameter p)=_; rw [map_mul,line_x,parameter_image]
  rw [hN,hD]
  rcases mark with rfl|rfl
  · by_cases root : d.eval 0=0
    · have div : X∣d := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero]; exact root)
      obtain ⟨d₁,split⟩ := div
      have factor : pull d-C (coeQ c)*(X*pull p)=X*(otherFactor lineQ*pull d₁-C (coeQ c)*pull p) := by
        simp only [pull,split,Polynomial.map_mul,map_X,mul_comp,X_comp]
        change X*otherFactor lineQ*_ - _ = _; ring
      have lower := (rootMultiplicity_pos nn).mpr (show (pull d).IsRoot 0 by rw [IsRoot,pull_zero,root,map_zero])
      have limit := other_factor_contact p d₁ c (reduced root) cn
      rw [factor,rootMultiplicity_mul (mul_ne_zero X_ne_zero limit.1)]
      have xord := (position_orders lineQ q_nonzero 1).1
      simp only [pow_one] at xord
      omega
    · have no : ¬(pull d-C (coeQ c)*(X*pull p)).IsRoot 0 := by
        simpa only [IsRoot,eval_sub,eval_mul,eval_X,zero_mul,mul_zero,sub_zero,pull_zero,map_eq_zero] using root
      rw [rootMultiplicity_eq_zero no]; omega
  · let b := 2/(3*lineQ)
    have no : ¬(pull d-C (coeQ c)*(X*pull p)).IsRoot b := by
      intro root
      change (pull d-C (coeQ c)*(X*pull p)).eval (2/(3*lineQ))=0 at root
      simp only [eval_sub,eval_mul,eval_C,eval_X,pull_secondary] at root
      by_cases pn : p.eval 0=0
      · rw [pn,map_zero,mul_zero,mul_zero,sub_zero,map_eq_zero] at root
        exact reduced root pn
      · have value : b=coeQ (d.eval 0/(c*p.eval 0)) := by
          rw [map_div₀,map_mul,eq_div_iff (mul_ne_zero ((map_ne_zero_iff _ coeQ.injective).mpr cn) ((map_ne_zero_iff _ coeQ.injective).mpr pn))]
          change (2/(3*lineQ))*(coeQ c*coeQ (p.eval 0))=coeQ (d.eval 0)
          linear_combination -root
        apply surviving_position_transcendental
        change IsAlgebraic ℚ b
        rw [value]; exact isAlgebraic_algebraMap _
    rw [rootMultiplicity_eq_zero no]; omega

#print axioms other_factor_contact
#print axioms physical_scale_contact
end
end CubicDescentAssembly.ScaledPosition

-- DescentCoveredPhysicalExclusion.lean SHA256 e59d6baf90314d37f9918e42a63c9220ba27e5713fb51e3195f25cbca333e514

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification
noncomputable section
attribute [-instance] positionFieldComm

theorem covered_physical_observable_excluded (B : BaseLine) (bn : B≠0)
    (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    let s : SourceLine := RatFunc.X/RatFunc.C B
    embedLine (s^2*(s-9)/(s-1)) ∉ generatedOverParameter (embedChart P) (embedChart Q) := by
  intro s mem
  let N := inParameter B.denom
  let D := x*inParameter B.num
  obtain ⟨nn,dn,rel,adj⟩ := ScaledPosition.original_parameter_fraction B bn
  have contact (t : LineField) (mark : t=0 ∨ t=2/(3*lineQ))
      (_ : (onLine N).rootMultiplicity t=(onLine D).rootMultiplicity t)
      (k : LineField) (levels : k=1 ∨ k=9) :
      (onLine N-C k*onLine D).rootMultiplicity t≤(onLine N).rootMultiplicity t+1 := by
    rcases levels with rfl|rfl
    · simpa only [map_one] using ScaledPosition.physical_scale_contact B 1 one_ne_zero t mark
    · simpa only [map_ofNat] using ScaledPosition.physical_scale_contact B 9 (by norm_num) t mark
  have orders := covered_observable_orders 0 (2/(3*lineQ)) (onLine N) (onLine D) nn dn adj contact
  let U := N^2*(N-9*D)
  let V := D^2*(N-D)
  have nu : onLine U=(onLine N)^2*(onLine N-C 9*onLine D) := by simp only [U,map_mul,map_pow,map_sub,map_ofNat]
  have dv : onLine V=(onLine D)^2*(onLine N-C 1*onLine D) := by simp [V]
  have un : U≠0 := fun z => orders.1 (nu.symm.trans (z ▸ map_zero _))
  have vn : V≠0 := fun z => orders.2.1 (dv.symm.trans (z ▸ map_zero _))
  have sn : s-1≠0 := by
    intro z
    have eqn := (div_eq_iff ((map_ne_zero_iff _ RatFunc.C_injective).mpr bn)).mp (sub_eq_zero.mp z)
    have trans := RatFunc.transcendental_X (K:=BaseLine)
    apply trans
    rw [one_mul] at eqn
    rw [eqn]; exact isAlgebraic_algebraMap _
  have frac : embedChart (coefficient V)*embedLine (s^2*(s-9)/(s-1))=embedChart (coefficient U) := by
    rw [←physicalLine_chart,←physicalLine_chart,←map_mul]
    apply congrArg embedLine
    change physicalLine N=physicalLine D*s at rel
    simp only [V,U,map_mul,map_pow,map_sub,map_ofNat,rel]
    field_simp <;> ring
  have equal := regular_pair_requires_line_balance (RingHom.id LineField) P Q unit U V un vn _ frac mem
  simp only [Polynomial.map_id,RingHom.id_apply] at equal
  change fractionOrder 0 (onLine U) (onLine V)=fractionOrder (2/(3*lineQ)) (onLine U) (onLine V) at equal
  rw [nu,dv] at equal
  exact orders.2.2 equal

/-- Regeneration by a regular unit pair forces a wholly missing geometric
fibre for an actual degree-three rational position and arbitrary rational twist. -/
theorem regenerative_cubic_has_missing_fibre {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {r : K} (hr : Transcendental ℚ r) (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    max v.num.natDegree v.denom.natDegree=3 →
    generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q) →
    ∃ w : Option K, ∀ a : K, a≠0 → fibreValue N D a≠w := by
  classical
  intro v N D deg eqn
  by_contra! all
  have finite (b : K) : ∃ a : K, a≠0 ∧ D.eval a≠0 ∧ N.eval a/D.eval a=b := by
    obtain ⟨a,an,f⟩ := all (some b)
    by_cases dz : D.eval a=0
    · simp [fibreValue,dz] at f
    · exact ⟨a,an,dz,by simpa only [fibreValue,if_neg dz,Option.some.injEq] using f⟩
  have pole : ∃ a : K, a≠0 ∧ D.eval a=0 := by
    obtain ⟨a,an,f⟩ := all none
    exact ⟨a,an,by by_contra dz; simp [fibreValue,dz] at f⟩
  have hp : embedChart P ∈ generatedOverParameter u (twistedMomentum u h) := by
    rw [eqn]; apply Subfield.subset_closure; simp
  have hq : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h) := by
    rw [eqn]; apply Subfield.subset_closure; simp
  obtain ⟨B,bn,_,obs⟩ := covered_pair_requires_original_observable hr u h (regenerative_derivative_ne u h P Q unit eqn)
    P Q unit hp hq deg finite pole
  apply covered_physical_observable_excluded B bn P Q unit
  have incl : targetPositions u ≤ generatedOverParameter u (twistedMomentum u h) := by
    apply Subfield.closure_mono; rintro _ (rfl|rfl) <;> simp
  rw [←eqn]
  apply incl
  rw [←target_line_image]
  exact ⟨_,obs,rfl⟩

/-- Every regenerative cubic has exactly one missing fibre and all its
triple ramification is outside the physical chart. -/
theorem regenerative_cubic_exceptional_fibre {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {r : K} (hr : Transcendental ℚ r) (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    max v.num.natDegree v.denom.natDegree=3 →
    generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q) →
    (∃! w : Option K, ∀ a : K, a≠0 → fibreValue N D a≠w) ∧
      ∀ z : K, z≠0 → fibreIndex N D z≠3 := by
  intro v ι N D degree eqn
  obtain ⟨w,miss⟩ := regenerative_cubic_has_missing_fibre hr u h P Q unit degree eqn
  refine ⟨⟨w,miss,fun t other => ?_⟩,fun z zn triple => ?_⟩
  · exact at_most_one_missing_fibre ι u (twistedMomentum u h) P Q unit 3 (by decide) degree eqn t w other miss
  · exact missing_and_interior_triple_no_regeneration ι u (twistedMomentum u h) P Q unit z zn w degree triple miss eqn

#print axioms covered_physical_observable_excluded
#print axioms regenerative_cubic_has_missing_fibre
#print axioms regenerative_cubic_exceptional_fibre
end
end CubicDescentAssembly
