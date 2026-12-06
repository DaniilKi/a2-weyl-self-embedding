-- Original cubic regeneration would contradict the birational affine Weyl theorem.
import DescentAffineReductionBatch
import DescentRamifiedRowTransfer
import DescentAffineDivisionEquality

-- DescentMissingPhysicalDouble.lean SHA256 5ef9ecf46684069d04cf4c29f319dc243d99fee014070a059f230f05c0b6be86

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre CubicPrincipalCoefficient
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Moving the missing value to infinity eliminates all physical poles
of the new reduced position, including previously ramified poles. -/
theorem normalized_denominator_nonzero {r : K} (hr : Transcendental ℚ r) (u : positionField) (b : Option BaseLine) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let z := positionLineEquiv (missingTargetChart u b)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ a : K, a≠0 → fibreValue (v.num.map ι) (v.denom.map ι) a≠b.map ι) →
    ∀ a : K, a≠0 → (z.denom.map ι).eval a≠0 := by
  intro v ι z pos missing a an
  cases b with
  | none =>
    intro zero
    change (v.denom.map ι).eval a=0 at zero
    exact missing a an (by simp [fibreValue,zero])
  | some t =>
    have shifted : z=(v-RatFunc.C t)⁻¹ := by
      change positionLineEquiv ((u-positionLineEquiv.symm (RatFunc.C t))⁻¹)=_
      rw [map_inv₀,map_sub,positionLineEquiv.apply_symm_apply]
    have nz : v-RatFunc.C t≠0 := by intro dead; rw [sub_eq_zero.mp dead] at pos; simp at pos
    obtain ⟨l,ln,_,den⟩ := reciprocal_shifted_pair v t nz
    rw [←shifted] at den
    have red : (v.denom.map ι).eval a=0 → (v.num.map ι).eval a≠0 := by
      obtain ⟨A,B,bez⟩ := v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)
      intro dz nz
      have E := congrArg (eval a) bez
      simpa [nz,dz] using E
    intro zero
    rw [den,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_mul,map_C,map_C,eval_mul,eval_C] at zero
    have root := (mul_eq_zero.mp zero).resolve_left ((map_ne_zero_iff _ ι.injective).mpr ln)
    exact missing a an (finite_fibre_index _ _ a (some (ι t)) red root).1

/-- This chosen physical double has both its normalized scalar coordinate
and its regular-mate obstruction in one and the same source germ. -/
theorem double_germ_and_obstruction {r a : K} (hr : Transcendental ℚ r) (an : a≠0) (u : positionField) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree → D.eval a≠0 → fibreIndex N D a=2 →
    ∃ (c : SourceGerm K) (w : K), c.r=r ∧ c.a=a ∧
      meromorphicGerm c.onRegular c.onRegular_injective u=series K (PowerSeries.C w+PowerSeries.X^2) ∧
      ∀ (f : ℕ → PowerSeries K) (j : ℕ), bracket (c.onPositions 0 u) (localOperator 0 f j)≠1 := by
  intro v N D pos finite index
  obtain ⟨s,k,sr,sa,nk,chart⟩ := position_chart_at_point hr an u pos
  obtain ⟨c,φ,cr,ca,ev,constant,power⟩ := s.absorb_point_scale 2 (by decide) k nk
  rcases chart with ⟨_,H⟩|⟨pole,_⟩
  · let w := N.eval a/D.eval a
    have ix : (N-C w*D).rootMultiplicity a=2 := by simpa only [fibreIndex,ite_eq_right finite] using index
    rw [ix] at H
    let z : PowerSeries K := PowerSeries.C w+PowerSeries.X^2
    have germ : meromorphicGerm c.onRegular c.onRegular_injective u=series K z := by
      rw [ev,H,(series K).map_add,φ.map_add,constant,power,(series K).map_add,(series K).map_pow]
    refine ⟨c,w,cr.trans sr,ca.trans sa,germ,?_⟩
    have val : c.onPositions 0 u=seriesEmbedding 0 z := by
      change (fractionGerm c.onRegular c.onRegular_injective 0 u).val=_
      rw [←meromorphicGerm_at,germ,meromorphic_series]
    let f := seriesEmbedding (K:=K) 0
    let : CharZero (LocalDivision K 0) := charZero_of_injective_ringHom (f:=f.comp PowerSeries.C)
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

#print axioms normalized_denominator_nonzero
#print axioms double_germ_and_obstruction
end
end CubicDescentAssembly

-- DescentRamifiedPolynomialAlgebra.lean SHA256 a66f7038e660211487d50a9c00a45f14e67b7514a4ce50dc526662379d8206d0

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre AlgebraicAnalysis OreDivision OreAssociativity CubicOreDescent
open Polynomial CubicPrincipalCoefficient
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

def affinePolynomialAlgebra (a b : LocalDivision K 0) : Subring (LocalDivision K 0) :=
  Subring.closure (Set.range ((seriesEmbedding 0).comp (PowerSeries.C : K →+* PowerSeries K)) ∪ {a,b})

private def polynomialDeriv (K : Type*) [Field K] : OreDivisionDerivation (Polynomial K) where
  toFun := Polynomial.derivative
  map_zero' := map_zero _
  map_add' := map_add _
  leibniz' a b := by rw [derivative_mul]; abel

private def polyTarget {L : Type*} [DivisionRing L] (s : RatFunc K →+* L) (d : L)
    (rule : ∀ f, d*s f-s f*d=s (targetRationalDerivative f)) :
    OreAmbient (Polynomial K) L (polynomialDeriv K) where
  embed := s.comp targetPolynomial
  x := d
  relation p := by
    have jac := rule (targetPolynomial p)
    have h : targetRationalDerivative (targetPolynomial p)=targetPolynomial p.derivative := by
      simp [targetRationalDerivative,targetPolynomial,RatFunc.num_algebraMap,RatFunc.denom_algebraMap]
    rw [h] at jac
    exact (sub_eq_iff_eq_add.mp jac).trans (add_comm _ _)

private theorem regular_germ_op (c : SourceGerm K) (P : longitudinal) :
    c.onOperators 0 (chartSource P) ∈ (regularRealization (K:=K) 0).range := by
  rw [chartSource,c.onOperators_regular]
  obtain ⟨a,j,rep⟩ := regular_at_ramification c.r c.a c.interior 0 c.S c.T c.ht c.st P
  rw [rep,localOperator]
  apply Subring.sum_mem
  intro i _
  let S := (regularRealization (K:=K) 0).range
  have coef : seriesEmbedding 0 (a i) ∈ S := ⟨normalCoefficient _ _,regularRealization_coeff 0 _⟩
  have dx : localDerivative K 0 ∈ S := ⟨normalVariable _,regularRealization_variable 0⟩
  exact S.mul_mem coef (S.pow_mem dx i)

private theorem represent_regular (t : LocalDivision K 0) (regular : t ∈ (regularRealization (K:=K) 0).range) :
    ∃ (a : ℕ → PowerSeries K) (j : ℕ), localOperator 0 a j=t := by
  obtain ⟨L,h⟩ := regular
  obtain ⟨p,rfl⟩ := normalForm_surjective _ L
  refine ⟨p.coeff,p.natDegree,?_⟩
  change oreLift _ _ (normalForm _ p)=_ at h
  rw [oreLift_normalForm] at h
  have normal : p.eval₂ (seriesEmbedding 0) (localDerivative K 0)=t := (eval₂_eq_sum ..).trans h
  simpa only [eval₂_eq_sum_range,localOperator] using normal

/-- Polynomial generation of the ordinary derivative makes its ramified
image a regular differential mate in the original physical ring. -/
theorem polynomial_generation_gives_mate (c : SourceGerm K) (u h : positionField) (hn : positionDerivative u≠0)
    (b : K) (e : ℕ) (he : e≠0) (coord : meromorphicGerm c.onRegular c.onRegular_injective u=
      series K (PowerSeries.C b+PowerSeries.X^e)) (F : RatFunc K)
    (P Q : longitudinal) (p q : Polynomial (Polynomial K))
    (pa : c.onOperators 0 (chartSource P)=ramifiedRowAt c u h b e he F p)
    (qa : c.onOperators 0 (chartSource Q)=ramifiedRowAt c u h b e he F q)
    (member : localDerivative K 0 ∈ affinePolynomialAlgebra (affineRowAt 0 p) (affineRowAt 0 q)) :
    ∃ (a : ℕ → PowerSeries K) (j : ℕ), bracket (c.onPositions 0 u) (localOperator 0 a j)=1 := by
  let s := finiteScalar (0 : K) 0
  let D := localDerivative K 0
  let t := ramifiedScalar b e he 0
  let d := ramifiedOrdinary c u h b e he 0 F
  let A := polyTarget s D (fun f => finite_scalar_derivative f 0 0)
  let B := polyTarget t d (ramified_scalar_derivative c u h hn b e he coord 0 F)
  let α := oreLift (polynomialDeriv K) A
  let β := oreLift (polynomialDeriv K) B
  have sa (v : Polynomial (Polynomial K)) : α (normalForm _ v)=affineRowAt 0 v := by
    exact (oreLift_normalForm ..).trans (eval₂_eq_sum ..).symm
  have sb (v : Polynomial (Polynomial K)) : β (normalForm _ v)=ramifiedRowAt c u h b e he F v := by
    exact (oreLift_normalForm ..).trans (eval₂_eq_sum ..).symm
  let : CharZero (LocalDivision K 0) := charZero_of_injective_ringHom (f:=(seriesEmbedding 0).comp PowerSeries.C)
    ((seriesEmbedding_injective 0).comp (PowerSeries.C_injective (R:=K)))
  have faithful : Function.Injective α := by
    apply oreLift_injective (polynomialDeriv K) A (s (targetPolynomial X))
      (s.injective.comp (IsFractionRing.injective (Polynomial K) (RatFunc K)))
    · have rel := A.relation X
      change D*s (targetPolynomial X)=s (targetPolynomial X)*D+s (targetPolynomial X.derivative) at rel
      rw [derivative_X,map_one,map_one] at rel
      exact sub_eq_iff_eq_add.mpr (rel.trans (add_comm _ _))
    · intro a
      exact (Commute.all (targetPolynomial a) (targetPolynomial X)).map s
  let S := (regularRealization (K:=K) 0).range
  have inc : affinePolynomialAlgebra (affineRowAt 0 p) (affineRowAt 0 q) ≤ (S.comap β).map α := by
    apply Subring.closure_le.mpr
    rintro _ (⟨k,rfl⟩|L)
    · refine ⟨normalCoefficient _ (C k),?_,?_⟩
      · change β (normalCoefficient _ (C k)) ∈ S
        have image : β (normalCoefficient _ (C k))=t (RatFunc.C k) :=
          (oreLift_coefficient ..).trans (congrArg t (RatFunc.algebraMap_C k))
        rw [image,ramified_constant]; exact ⟨normalCoefficient _ _,regularRealization_coeff 0 _⟩
      · have image : α (normalCoefficient _ (C k))=s (RatFunc.C k) :=
          (oreLift_coefficient ..).trans (congrArg s (RatFunc.algebraMap_C k))
        rw [image]
        have C₁ := ramified_constant (0 : K) k 1 one_ne_zero 0
        change meromorphicLocal 0 (finiteExpansion 0 (RatFunc.C k))=seriesEmbedding 0 (PowerSeries.C k)
        simpa only [ramifiedScalar,RingHom.comp_apply,ramifiedExpansion_one] using C₁
    · rcases L with rfl|rfl
      · refine ⟨normalForm _ p,?_,sa p⟩
        change β (normalForm _ p) ∈ S
        rw [sb,←pa]; exact regular_germ_op c P
      · refine ⟨normalForm _ q,?_,sa q⟩
        change β (normalForm _ q) ∈ S
        rw [sb,←qa]; exact regular_germ_op c Q
  obtain ⟨v,reg,eqn⟩ := inc member
  have var : α (normalVariable _)=D := oreLift_variable ..
  have ve : v=normalVariable _ := faithful (eqn.trans var.symm)
  rw [ve] at reg
  have im : β (normalVariable _)=d := oreLift_variable ..
  have regular : d ∈ S := im ▸ reg
  obtain ⟨a,j,rep⟩ := represent_regular d regular
  refine ⟨a,j,?_⟩
  rw [rep,←ramified_position c u b e he coord 0]
  have deriv := ramified_scalar_derivative c u h hn b e he coord 0 F RatFunc.X
  have dx : targetRationalDerivative (RatFunc.X : RatFunc K)=1 := by
    simp [targetRationalDerivative,targetPolynomial]
  dsimp only at deriv
  rw [dx,map_one] at deriv
  exact deriv

#print axioms polynomial_generation_gives_mate
end
end CubicDescentAssembly

-- DescentCubicBirationalBoundary.lean SHA256 cd0785005dbe27563203a362c55b1f26cdb0bacd20c10b0773ae572e0282e774

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre AlgebraicAnalysis AlgebraicAnalysis.Weyl OreDivision OreAssociativity Polynomial
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Original inverse fractions imply birationality for the two specified
polynomial rows in any one faithful normalized source realization. -/
private theorem division_of_physical_rows (r : K) (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (eqn : generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q))
    (Γ : NormalOre sourceDerivation →+* LocalDivision K 0) (inj : Function.Injective Γ) (F : RatFunc K)
    (param : Γ (chartSource (coefficient (x*y)))=seriesEmbedding 0 (PowerSeries.C r))
    (pos : Γ (normalCoefficient sourceDerivation u)=localCoordinate K 0)
    (mom : Γ (genericMomentum u h)=localDerivative K 0+finiteScalar 0 0 F)
    (p q : Polynomial (Polynomial K)) (pa : Γ (chartSource P)=affineRowAt 0 p) (qa : Γ (chartSource Q)=affineRowAt 0 q) :
    affineDivision (affineRowAt 0 p) (affineRowAt 0 q)=affineDivision (localCoordinate K 0) (localDerivative K 0) := by
  obtain ⟨χ,hp,hq,zfrac,dfrac⟩ := original_inverse_right_fractions u h P Q unit eqn
  let ι := Γ.comp (extendChart.comp chartNormal)
  let θ := ι.comp (polynomialMap χ)
  have frac (L : NormalOre sourceDerivation) (live : hasSourceFraction χ L) : wordRightFraction θ (Γ L) := by
    obtain ⟨n,d,live,rep⟩ := live
    exact ⟨n,d,(map_ne_zero_iff _ inj).mpr live,(Γ.map_mul _ _).symm.trans (congrArg Γ rep)⟩
  apply affine_inverse_words_generate r p q F θ _ _ _ (pos ▸ frac _ zfrac) (mom ▸ frac _ dfrac)
  · change ι (polynomialMap χ X)=_
    rw [show polynomialMap χ X=coefficient (x*y) from eval₂_X ..]; exact param
  · change ι (polynomialMap χ (C _))=_
    rw [show polynomialMap χ (C (generator ℚ 1 (.inl 0)))=χ _ from eval₂_C ..,hp]; exact pa
  · change ι (polynomialMap χ (C _))=_
    rw [show polynomialMap χ (C (generator ℚ 1 (.inr 0)))=χ _ from eval₂_C ..,hq]; exact qa

/-- A regenerating original cubic would yield a unit pair in the ordinary
affine Weyl algebra that generates its division ring and omits its derivative
from the polynomial subalgebra. -/
theorem regenerative_cubic_birational_boundary {r : K} (hr : Transcendental ℚ r) (u h : positionField)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (eqn : generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q)) :
    ∃ p q : Polynomial (Polynomial K),
      affineRowAt 0 q*affineRowAt 0 p-affineRowAt 0 p*affineRowAt 0 q=1 ∧
      affineDivision (affineRowAt 0 p) (affineRowAt 0 q)=affineDivision (localCoordinate K 0) (localDerivative K 0) ∧
      localDerivative K 0 ∉ affinePolynomialAlgebra (affineRowAt 0 p) (affineRowAt 0 q) := by
  have pos : 0 < max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree := by omega
  obtain ⟨b,miss,sheets⟩ := regenerative_unique_exceptional_chart hr u h P Q unit degree eqn
  let z := missingTargetChart u b
  have ez := (missing_target_field u h (regenerative_derivative_ne u h P Q unit eqn) b).trans eqn
  have hn := regenerative_derivative_ne z h P Q unit ez
  obtain ⟨dz,simple⟩ := normalized_target_simple_data hr u b pos sheets
  have zpos := dz.symm ▸ pos
  obtain ⟨a,an,ix⟩ := regenerative_has_interior_double hr z h P Q unit (dz.trans degree) ez
  have finite := normalized_denominator_nonzero hr u b pos miss a an
  obtain ⟨c,w,cr,_,coord,bad⟩ := double_germ_and_obstruction hr an z zpos finite ix
  obtain ⟨F,Γ,inj,par,x₀,d₀,rows⟩ := faithful_affine_ramified_rows hr z h hn zpos simple
  have hp : embedChart P ∈ generatedOverParameter z (twistedMomentum z h) := by
    rw [ez]; exact Subfield.subset_closure (by simp)
  have hq : embedChart Q ∈ generatedOverParameter z (twistedMomentum z h) := by
    rw [ez]; exact Subfield.subset_closure (by simp)
  obtain ⟨p,pa,pullP⟩ := rows P hp
  obtain ⟨q,qa,pullQ⟩ := rows Q hq
  let ι := Γ.comp (extendChart.comp chartNormal)
  have ep : ι P=affineRowAt 0 p := pa
  have eq : ι Q=affineRowAt 0 q := qa
  have br : affineRowAt 0 q*affineRowAt 0 p-affineRowAt 0 p*affineRowAt 0 q=1 := by
    apply sub_eq_iff_eq_add.mpr
    simpa only [ι.map_mul,ι.map_add,ι.map_one,ep,eq] using congrArg ι (sub_eq_iff_eq_add.mp unit)
  refine ⟨p,q,br,division_of_physical_rows r z h P Q unit ez Γ inj F par x₀ d₀ p q ep eq,?_⟩
  intro preg
  obtain ⟨v,j,mate⟩ := polynomial_generation_gives_mate c z h hn w 2 (by decide) coord F P Q p q
    (pullP c w 2 (by decide) cr coord) (pullQ c w 2 (by decide) cr coord) preg
  exact bad v j mate

/-- Exact remaining affine Weyl implication, over the actual algebraic
closure of ℚ(r). This is an explicit theorem parameter. -/
theorem cubic_no_regeneration_of_birational_weyl
    (birational : let K := AlgebraicClosure BaseLine
      ∀ p q : Polynomial (Polynomial K), affineRowAt 0 q*affineRowAt 0 p-affineRowAt 0 p*affineRowAt 0 q=1 →
      affineDivision (affineRowAt 0 p) (affineRowAt 0 q)=affineDivision (localCoordinate K 0) (localDerivative K 0) →
      localDerivative K 0 ∈ affinePolynomialAlgebra (affineRowAt 0 p) (affineRowAt 0 q))
    (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3) :
    generatedOverParameter u (twistedMomentum u h)≠generatedOverParameter (embedChart P) (embedChart Q) := by
  let K := AlgebraicClosure BaseLine
  let g := algebraMap BaseLine K
  let f := (aeval (R:=ℚ) (g RatFunc.X)).toRingHom
  let j := g.comp (algebraMap (Polynomial ℚ) BaseLine)
  have maps : f=j := by
    apply Polynomial.ringHom_ext
    · intro a; exact DFunLike.congr_fun (Subsingleton.elim (f.comp C) (j.comp C)) a
    · simp [f,j,RatFunc.algebraMap_X]
  have hr : Transcendental ℚ (g RatFunc.X) := by
    apply transcendental_iff_injective.mpr
    change Function.Injective f
    rw [maps]; exact g.injective.comp (RatFunc.algebraMap_injective ℚ)
  intro eqn
  obtain ⟨p,q,br,eqn,missing⟩ := regenerative_cubic_birational_boundary hr u h P Q unit degree eqn
  exact missing (birational p q br eqn)

#print axioms regenerative_cubic_birational_boundary
#print axioms cubic_no_regeneration_of_birational_weyl
end
end CubicDescentAssembly
