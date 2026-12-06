-- Generated from the scaled physical source and actual split-triple exclusion.
import DescentCyclicBatch
import DescentSplitOrders

-- DescentScaledPresentation.lean SHA256 3413d074dc368e00ed1873e0191307522a5c027882db8f81af55beb1fd7e471c

namespace CubicDescentAssembly.ScaledPosition
open Polynomial CubicComponentBalance CubicComponentBalance.Chart
noncomputable section

private def parameterMap : Polynomial ℚ →+* A := eval₂RingHom MvPolynomial.C (x*y)

theorem line_x : onLine x=X := by simp [onLine,lineCoordinate,x,MvPolynomial.finSuccEquiv_X_zero]

theorem parameter_image (p : Polynomial ℚ) :
    onLine (inParameter p)=(p.map (Rat.castHom LineField)).comp (parameter lineQ) := by
  have on_q : onLine q=C lineQ := by
    change (((MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ (0 : Fin 1))))).map _)=_
    rw [MvPolynomial.finSuccEquiv_X_succ,map_C]; rfl
  have xy : onLine (x*y)=parameter lineQ := by
    change onLine (x*(2-3*x*q))=_
    rw [map_mul,map_sub,map_ofNat,map_mul,map_mul,map_ofNat,line_x,on_q]
    simp only [parameter,map_mul,map_ofNat]; ring
  let g := (compRingHom (parameter lineQ)).comp (mapRingHom (Rat.castHom LineField))
  have eqn : onLine.comp parameterMap=g := by
    apply Polynomial.ringHom_ext
    · intro t; exact DFunLike.congr_fun (Subsingleton.elim ((onLine.comp parameterMap).comp C) (g.comp C)) t
    · simpa [parameterMap,g] using xy
  exact DFunLike.congr_fun eqn p

theorem parameter_live (p : Polynomial ℚ) (hp : p≠0) : onLine (inParameter p)≠0 := by
  intro z
  have i := Polynomial.map_injective _ (IsFractionRing.injective BasePolys LineField)
  have zero : inParameter p=0 := lineCoordinate.injective
    ((i (z.trans (Polynomial.map_zero _).symm)).trans lineCoordinate.map_zero.symm)
  have nz := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr
    ((map_ne_zero_iff (algebraMap (Polynomial ℚ) BaseLine) (RatFunc.algebraMap_injective ℚ)).mpr hp)
  apply nz
  rw [← physical_base_polynomial,zero,map_zero]

/-- In the original orientation t=1/x, the ratio t/B has consecutive
orders at the physical components and explicit integral representatives. -/
theorem original_parameter_fraction (B : BaseLine) (bn : B≠0) :
    let N := inParameter B.denom
    let D := x*inParameter B.num
    onLine N≠0 ∧ onLine D≠0 ∧
    physicalLine N=physicalLine D*(RatFunc.X/RatFunc.C B) ∧
    fractionOrder 0 (onLine N) (onLine D)+1=fractionOrder (2/(3*lineQ)) (onLine N) (onLine D) := by
  intro N D
  letI : CharZero BasePolys := charZero_of_injective_ringHom (MvPolynomial.C_injective (R:=ℚ) (σ:=Fin 1))
  letI : CharZero LineField := charZero_of_injective_algebraMap (IsFractionRing.injective BasePolys LineField)
  have qn : lineQ≠0 := (map_ne_zero_iff _ (IsFractionRing.injective BasePolys LineField)).mpr
    (MvPolynomial.X_ne_zero (0 : Fin 1))
  have nn := parameter_live B.denom B.denom_ne_zero
  have dn := parameter_live B.num (RatFunc.num_ne_zero bn)
  refine ⟨nn,by simpa only [D,map_mul,line_x] using mul_ne_zero X_ne_zero dn,?_,?_⟩
  · have rel := (div_eq_iff ((map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr B.denom_ne_zero)).mp
      (RatFunc.num_div_denom B)
    have n' : RatFunc.C B≠(0:SourceLine) := (map_ne_zero_iff _ RatFunc.C_injective).mpr bn
    simp only [N,D,map_mul,physical_x_parameter,physical_base_polynomial,rel,map_mul]
    field_simp [RatFunc.X_ne_zero,n']
  · have bal (p : Polynomial ℚ) := scalar_balance lineQ qn (p.map (Rat.castHom LineField))
    have h0 := bal B.denom
    have h1 := bal B.num
    change ((B.denom.map _).comp _).rootMultiplicity 0=((B.denom.map _).comp _).rootMultiplicity _ at h0
    change ((B.num.map _).comp _).rootMultiplicity 0=((B.num.map _).comp _).rootMultiplicity _ at h1
    simp only [← parameter_image] at h0 h1
    have xx := position_orders lineQ qn 1
    simp only [pow_one] at xx
    simp only [N,D,map_mul,line_x,fractionOrder,rootMultiplicity_mul (mul_ne_zero X_ne_zero dn),xx.1,xx.2,h0,h1]
    omega

#print axioms parameter_image
#print axioms parameter_live
#print axioms original_parameter_fraction
end
end CubicDescentAssembly.ScaledPosition

-- DescentSplitPhysicalExclusion.lean SHA256 adbcefcd0a6492c8a57f00fd0eb0901d5c2efb9116ae66d9aba127da426e4bd9

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification
noncomputable section
attribute [-instance] positionFieldComm

/-- Transfer the split-triple observable from the actual source line to
the two component valuations of any proposed regular Weyl pair. -/
theorem split_physical_observable_excluded (B : BaseLine) (bn : B≠0) (i : ℕ) (shape : i=1 ∨ i=2)
    (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    let s : SourceLine := RatFunc.X/RatFunc.C B
    embedLine ((s-1)^3/s^i) ∉ generatedOverParameter (embedChart P) (embedChart Q) := by
  intro s mem
  let N := inParameter B.denom
  let D := x*inParameter B.num
  obtain ⟨nn,dn,rel,adj⟩ := ScaledPosition.original_parameter_fraction B bn
  let U := (N-D)^3
  let V := N^i*D^(3-i)
  have ordr := split_observable_orders 0 (2/(3*lineQ)) (onLine N) (onLine D) nn dn adj i shape
  have nu : onLine U=(onLine N-onLine D)^3 := by simp [U]
  have dv : onLine V=(onLine N)^i*(onLine D)^(3-i) := by simp [V]
  have un : U≠0 := fun z => ordr.1 (nu.symm.trans (z ▸ map_zero _))
  have vn : V≠0 := fun z => mul_ne_zero (pow_ne_zero i nn) (pow_ne_zero (3-i) dn) (dv.symm.trans (z ▸ map_zero _))
  have sn : s≠0 := div_ne_zero RatFunc.X_ne_zero ((map_ne_zero_iff _ RatFunc.C_injective).mpr bn)
  have frac : embedChart (coefficient V)*embedLine ((s-1)^3/s^i)=embedChart (coefficient U) := by
    rw [←physicalLine_chart,←physicalLine_chart,←map_mul]
    apply congrArg embedLine
    change physicalLine N=physicalLine D*s at rel
    simp only [V,U,map_mul,map_pow,map_sub,rel]
    rcases shape with e|e <;> subst i <;> norm_num <;> field_simp <;> ring
  have equal := regular_pair_requires_line_balance (RingHom.id LineField) P Q unit U V un vn _ frac mem
  simp only [Polynomial.map_id,RingHom.id_apply] at equal
  change fractionOrder 0 (onLine U) (onLine V)=fractionOrder (2/(3*lineQ)) (onLine U) (onLine V) at equal
  rw [nu,dv] at equal
  exact ordr.2 equal

/-- Any missing geometric target fibre is incompatible with a triple at
a finite nonzero physical point of a regenerated cubic. The arbitrary
second generator in the proposed field includes every rational twist. -/
theorem missing_and_interior_triple_no_regeneration {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (ι : BaseLine →+* K) (u : positionField) (V : Ambient) (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (z : K) (zn : z≠0) (b : Option K) :
    let v := positionLineEquiv u
    let N := v.num.map ι
    let D := v.denom.map ι
    max v.num.natDegree v.denom.natDegree=3 → fibreIndex N D z=3 →
    (∀ a : K, a≠0 → fibreValue N D a≠b) →
    generatedOverParameter u V ≠ generatedOverParameter (embedChart P) (embedChart Q) := by
  intro v N D degree triple miss eqn
  obtain ⟨t,l,i,_,ln,cap,form⟩ := regenerative_missing_fibre ι u V P Q unit 3 (by decide) degree eqn b miss
  by_cases zero : i=0
  · subst i
    change pointFactor v.num v.denom t=C l*X^0 at form
    have low : (pointFactor N D (t.map ι)).natDegree=0 := by
      have mapped : pointFactor N D (t.map ι)=(pointFactor v.num v.denom t).map ι := by
        cases t <;> simp [pointFactor,N,D,Polynomial.map_sub,Polynomial.map_mul,map_C]
      rw [mapped,form]; simp
    have degree' : max N.natDegree D.natDegree=3 := by
      simpa only [N,D,natDegree_map_eq_of_injective ι.injective] using degree
    have cop : IsCoprime N D := v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)
    have nc (c : K) : N-C c*D≠0 := by
      intro dead
      have id := sub_eq_zero.mp dead
      have dd := natDegree_eq_zero_of_isUnit (cop.symm.isUnit_of_dvd ⟨C c,id.trans (mul_comm _ _)⟩)
      have bound := natDegree_C_mul_le c D
      rw [←id,dd] at bound; omega
    have dn : D≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr v.denom_ne_zero
    have atInf := infinity_fibre_order N D dn nc (t.map ι)
    simp only [degree',low,Nat.sub_zero] at atInf
    have ix : infinityIndex N D=3 := atInf (by decide)
    exact marked_triple_excludes ι u V P Q unit z zn degree triple (Or.inl ix) eqn
  · have shape : i=1 ∨ i=2 := by omega
    obtain ⟨B,bn,_,member⟩ := original_split_triple_observable ι v degree t l ln i shape form z zn triple
    apply split_physical_observable_excluded B bn i shape P Q unit
    have inside : embedLine ((RatFunc.X/RatFunc.C B-1)^3/(RatFunc.X/RatFunc.C B)^i) ∈ targetPositions u := by
      rw [←target_line_image]; exact ⟨_,member,rfl⟩
    rw [←eqn]
    have inc : targetPositions u ≤ generatedOverParameter u V := by
      apply Subfield.closure_mono; rintro _ (rfl|rfl) <;> simp
    exact inc inside

#print axioms split_physical_observable_excluded
#print axioms missing_and_interior_triple_no_regeneration
end
end CubicDescentAssembly
