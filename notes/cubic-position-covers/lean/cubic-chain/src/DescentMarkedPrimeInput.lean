import DescentStandardEndpointAudit

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre AlgebraicAnalysis AlgebraicAnalysis.Weyl OreDivision OreAssociativity Polynomial
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

/-- Finite polynomial identities and nonzero residues certify an exact
double fibre and a simple zero of its raw derivative numerator. -/
def finiteDoubleWitness (N D : Polynomial K) (a w : K) : Prop :=
  ∃ U V : Polynomial K, D.eval a≠0 ∧ U.eval a≠0 ∧ V.eval a≠0 ∧
    N-C w*D=(X-C a)^2*U ∧ N.derivative*D-N*D.derivative=(X-C a)*V ∧
    V.eval a=2*U.eval a*D.eval a

theorem finite_double_witness (N D : Polynomial K) (a : K) (dn : D.eval a≠0) (idx : fibreIndex N D a=2) :
    finiteDoubleWitness N D a (N.eval a/D.eval a) := by
  let w := N.eval a/D.eval a
  let A := N-C w*D
  have mult : A.rootMultiplicity a=2 := by simpa only [fibreIndex,ite_eq_right dn] using idx
  have live : A≠0 := by intro dead; simp [dead] at mult
  obtain ⟨U,fac,nd⟩ := A.exists_eq_pow_rootMultiplicity_mul_and_not_dvd live a
  rw [mult] at fac
  have un : U.eval a≠0 := fun dead => nd ((dvd_iff_isRoot).2 dead)
  let s := X-C a
  let V := 2*U*D+s*(U.derivative*D-U*D.derivative)
  have ev : V.eval a=2*U.eval a*D.eval a := by simp [V,s]
  have nn : V.eval a≠0 := ev ▸ mul_ne_zero (mul_ne_zero (by norm_num) un) dn
  have nf : N=s^2*U+C w*D := sub_eq_iff_eq_add.mp fac
  refine ⟨U,V,dn,un,nn,fac,?_,ev⟩
  have ds : s.derivative=1 := by simp [s]
  rw [nf]
  simp only [derivative_add,derivative_mul,derivative_pow,ds,derivative_C,zero_mul,Nat.cast_ofNat,map_ofNat]
  dsimp only [V,s]
  ring

/-- All data use the same geometric constant field, original source pair,
base-rational target chart, rational gauge, and finite doubled source mark. -/
structure MarkedPhysicalAffinePair (ι : BaseLine →+* K) (r : K) (u h : positionField) (P Q : longitudinal) where
  b : Option BaseLine
  c : SourceGerm K
  w : K
  p : Polynomial (Polynomial K)
  q : Polynomial (Polynomial K)
  F : RatFunc K
  θ : Polynomial (WeylAlg ℚ 1) →+* LocalDivision K 0
  base : c.r=r
  physical : c.a≠0
  degree : let v := positionLineEquiv (missingTargetChart u b)
    max v.num.natDegree v.denom.natDegree=3
  field_eq : let z := missingTargetChart u b
    generatedOverParameter z (twistedMomentum z h)=generatedOverParameter (embedChart P) (embedChart Q)
  finite : let v := positionLineEquiv (missingTargetChart u b)
    finiteDoubleWitness (v.num.map ι) (v.denom.map ι) c.a w
  coordinate : meromorphicGerm c.onRegular c.onRegular_injective (missingTargetChart u b)=
    series K (PowerSeries.C w+PowerSeries.X^2)
  sourceP : c.onOperators 0 (chartSource P)=ramifiedRowAt c (missingTargetChart u b) h w 2 (by decide) F p
  sourceQ : c.onOperators 0 (chartSource Q)=ramifiedRowAt c (missingTargetChart u b) h w 2 (by decide) F q
  regularP : ∃ f j, c.onOperators 0 (chartSource P)=localOperator 0 f j
  regularQ : ∃ f j, c.onOperators 0 (chartSource Q)=localOperator 0 f j
  param : θ X=seriesEmbedding 0 (PowerSeries.C r)
  wordP : θ (C (generator ℚ 1 (.inl 0)))=affineRowAt 0 p
  wordQ : θ (C (generator ℚ 1 (.inr 0)))=affineRowAt 0 q
  positionFraction : wordRightFraction θ (localCoordinate K 0)
  momentumFraction : wordRightFraction θ (localDerivative K 0+finiteScalar 0 0 F)
  unit : affineRowAt 0 q*affineRowAt 0 p-affineRowAt 0 p*affineRowAt 0 q=1
  generates : affineDivision (affineRowAt 0 p) (affineRowAt 0 q)=affineDivision (localCoordinate K 0) (localDerivative K 0)

private theorem normalized_double_at_value [IsAlgClosed K] {r a : K} (hr : Transcendental ℚ r) (an : a≠0)
    (u : positionField) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree → D.eval a≠0 → fibreIndex N D a=2 →
    ∃ c : SourceGerm K, c.r=r ∧ c.a=a ∧ meromorphicGerm c.onRegular c.onRegular_injective u=
      series K (PowerSeries.C (N.eval a/D.eval a)+PowerSeries.X^2) := by
  intro v N D pos finite index
  obtain ⟨s,k,sr,sa,nk,chart⟩ := position_chart_at_point hr an u pos
  obtain ⟨c,φ,cr,ca,ev,constant,power⟩ := s.absorb_point_scale 2 (by decide) k nk
  refine ⟨c,cr.trans sr,ca.trans sa,?_⟩
  rcases chart with ⟨_,H⟩|⟨pole,_⟩
  · have ix : (N-C (N.eval a/D.eval a)*D).rootMultiplicity a=2 := by simpa only [fibreIndex,ite_eq_right finite] using index
    rw [ix] at H
    rw [ev,H,(series K).map_add,φ.map_add,constant,power,(series K).map_add,(series K).map_pow]
  · exact (finite pole).elim

theorem regenerative_marked_physical_pair [IsAlgClosed K] {r : K} (hr : Transcendental ℚ r) (u h : positionField)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (eqn : generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q)) :
    Nonempty (MarkedPhysicalAffinePair (baseValue r hr) r u h P Q) := by
  have pos : 0 < max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree := by omega
  obtain ⟨b,miss,sheets⟩ := regenerative_unique_exceptional_chart hr u h P Q unit degree eqn
  let z := missingTargetChart u b
  let v := positionLineEquiv z
  let N := v.num.map (baseValue r hr)
  let D := v.denom.map (baseValue r hr)
  have ez := (missing_target_field u h (regenerative_derivative_ne u h P Q unit eqn) b).trans eqn
  obtain ⟨dz,simple⟩ := normalized_target_simple_data hr u b pos sheets
  have zpos := dz.symm ▸ pos
  obtain ⟨a,an,ix⟩ := regenerative_has_interior_double hr z h P Q unit (dz.trans degree) ez
  have finite := normalized_denominator_nonzero hr u b pos miss a an
  let w := N.eval a/D.eval a
  obtain ⟨c,cr,ca,coord⟩ := normalized_double_at_value hr an z zpos finite ix
  have cert := finite_double_witness N D a finite ix
  obtain ⟨F,Γ,inj,par,x₀,d₀,rows⟩ := faithful_affine_ramified_rows hr z h (regenerative_derivative_ne z h P Q unit ez) zpos simple
  obtain ⟨p,pa,pullP⟩ := rows P (by rw [ez]; exact Subfield.subset_closure (by simp))
  obtain ⟨q,qa,pullQ⟩ := rows Q (by rw [ez]; exact Subfield.subset_closure (by simp))
  obtain ⟨χ,hp,hq,zfrac,dfrac⟩ := original_inverse_right_fractions z h P Q unit ez
  let ι := Γ.comp (extendChart.comp chartNormal)
  let θ := ι.comp (polynomialMap χ)
  have frac (L : NormalOre sourceDerivation) (live : hasSourceFraction χ L) : wordRightFraction θ (Γ L) := by
    obtain ⟨n,d,live,rep⟩ := live
    exact ⟨n,d,(map_ne_zero_iff _ inj).mpr live,(Γ.map_mul _ _).symm.trans (congrArg Γ rep)⟩
  have param : θ X=seriesEmbedding 0 (PowerSeries.C r) := by
    change ι (polynomialMap χ X)=_
    rw [show polynomialMap χ X=coefficient (x*y) from eval₂_X ..]; exact par
  have px : θ (C (generator ℚ 1 (.inl 0)))=affineRowAt 0 p := by
    change ι (polynomialMap χ (C _))=_
    rw [show polynomialMap χ (C (generator ℚ 1 (.inl 0)))=χ _ from eval₂_C ..,hp]; exact pa
  have qx : θ (C (generator ℚ 1 (.inr 0)))=affineRowAt 0 q := by
    change ι (polynomialMap χ (C _))=_
    rw [show polynomialMap χ (C (generator ℚ 1 (.inr 0)))=χ _ from eval₂_C ..,hq]; exact qa
  have br : affineRowAt 0 q*affineRowAt 0 p-affineRowAt 0 p*affineRowAt 0 q=1 := by
    apply sub_eq_iff_eq_add.mpr
    have ep : ι P=affineRowAt 0 p := pa
    have eq : ι Q=affineRowAt 0 q := qa
    simpa only [ι.map_mul,ι.map_add,ι.map_one,ep,eq] using congrArg ι (sub_eq_iff_eq_add.mp unit)
  have reg (T : longitudinal) : ∃ f j, c.onOperators 0 (chartSource T)=localOperator 0 f j := by
    rw [chartSource,c.onOperators_regular]
    exact regular_at_ramification c.r c.a c.interior 0 c.S c.T c.ht c.st T
  have fx := x₀ ▸ frac _ zfrac
  have fd := d₀ ▸ frac _ dfrac
  exact ⟨⟨b,c,w,p,q,F,θ,cr,c.interior,dz.trans degree,ez,ca.symm ▸ cert,coord,
    pullP c w 2 (by decide) cr coord,pullQ c w 2 (by decide) cr coord,reg P,reg Q,param,px,qx,fx,fd,br,
    affine_inverse_words_generate r p q F θ param px qx fx fd⟩⟩

#print axioms finite_double_witness
#print axioms regenerative_marked_physical_pair
end
end CubicDescentAssembly
