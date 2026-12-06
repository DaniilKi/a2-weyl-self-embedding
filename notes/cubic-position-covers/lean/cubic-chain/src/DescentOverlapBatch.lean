-- Generated from the reciprocal germ and quotient-rule sources by pack_cyclic.py overlap.
import DescentOperatorsBatch
import CubicReciprocalMomentum

-- DescentReciprocalAction.lean SHA256 2698da3e324b3f681f6f2e5d28c5a12d93cc82249f56f3880fc4578abbad08a6

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre PowerSeries AlgebraicAnalysis OreDivision OreAssociativity
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

private theorem translated_local_gauge (c : SourceGerm K) (u h : positionField)
    (hn : positionDerivative u≠0) (b : K) (τ : Meromorphic K)
    (coord : meromorphicGerm c.onRegular c.onRegular_injective u=series K (C b+X))
    (residual : c.twistForm h-τ ∈ (series K).range) (m : ℕ) :
    ∃ ψ : LocalDivision K m →+* LocalDivision K m,
      (∀ a : positionField, ψ (c.onPositions m a)=c.onPositions m a) ∧
      (∀ L ∈ (regularRealization (K := K) m).range, ψ L ∈ (regularRealization (K := K) m).range) ∧
      ψ (c.onOperators m (genericMomentum u h))=localDerivative K m+meromorphicLocal m τ := by
  obtain ⟨R,res⟩ := residual
  have jac : (derivative c.S).subst c.T*derivative c.T=1 := by rw [← derivative_subst c.ht,c.st,derivative_X]
  have recover : c.jacobian m*meromorphicLocal m (c.twistForm h)=c.onPositions m h := by
    rw [twistForm,map_mul,meromorphic_series,meromorphicGerm_at,jacobian,← mul_assoc,← map_mul,jac,map_one,one_mul]; rfl
  have du := c.translated_jacobian m 1 u b (by simpa only [pow_one] using coord)
  obtain ⟨g,gu,act⟩ := c.regular_gauge_of_jacobian m 1 (by decide) u h hn du R τ (by
    rw [← recover,sub_eq_iff_eq_add.mp res.symm,map_add,meromorphic_series]; simp)
  have plain := target_scaled_relation (K := K) m 1 (by decide) (0 : PowerSeries K)
  simp at plain
  rw [plain] at act
  let G := seriesEmbedding m g
  have gn : g≠0 := by intro e; simp [e] at gu
  have nz : G≠0 := (map_ne_zero_iff _ (seriesEmbedding_injective m)).mpr gn
  let ψ : LocalDivision K m →+* LocalDivision K m := {
    toFun := fun a => G*a*G⁻¹
    map_one' := by simp [nz]
    map_mul' := by intro a b; simp only [mul_assoc,inv_mul_cancel_left₀ nz]
    map_zero' := by simp
    map_add' := by intro a b; simp [mul_add,add_mul] }
  refine ⟨ψ,?_,fun L hL => regular_gauge_member m g gu L hL,?_⟩
  · intro a
    have commute := (Commute.all (series K g) (meromorphicGerm c.onRegular c.onRegular_injective a)).map (meromorphicLocal m)
    rw [meromorphic_series,meromorphicGerm_at] at commute
    change Commute G (c.onPositions m a) at commute
    change G*c.onPositions m a*G⁻¹=_
    rw [commute.eq,mul_inv_cancel_right₀ nz]
  · change seriesEmbedding m g*c.onOperators m _*G⁻¹=_
    rw [act,mul_inv_cancel_right₀ nz]

private theorem local_reciprocal_momentum (c : SourceGerm K) (m : ℕ) (u h : positionField)
    (un : u.val≠0) (hn : positionDerivative u≠0) :
    c.onOperators m (genericMomentum u h)= -(c.onPositions m u⁻¹)^2*c.onOperators m (genericMomentum u⁻¹ h) := by
  have ds : sourceDerivation u⁻¹= -(u⁻¹*sourceDerivation u*u⁻¹) := Subtype.ext (reciprocal_derivative u un)
  have rel : (sourceDerivation u)⁻¹= -(u⁻¹)^2*(sourceDerivation u⁻¹)⁻¹ := by
    rw [ds]
    letI := positionFieldComm
    have nu : u≠0 := fun e => un (congrArg Subtype.val e)
    have nd : sourceDerivation u≠0 := fun e => hn (congrArg Subtype.val e)
    field_simp [nu,nd]
  rw [c.local_momentum,c.local_momentum,← map_inv₀,rel,map_mul,map_neg,map_pow,map_inv₀,mul_assoc]
  rw [map_inv₀]

def reciprocalOrdinary (m : ℕ) (twist : K) : LocalDivision K m :=
  -(localCoordinate K m)^2*localDerivative K m+meromorphicLocal m (germConst K twist)*localCoordinate K m

/-- At an actual simple pole of the geometric target, the same original
momentum, after the common rational translation, acts as −s²∂s+λs. The
map fixes original position scalars and preserves every regular operator. -/
theorem original_momentum_at_reciprocal_sheet (c : SourceGerm K) (u h : positionField)
    (hn : positionDerivative u≠0) (F : RatFunc K) (twist : K)
    (coord : meromorphicGerm c.onRegular c.onRegular_injective u⁻¹=uniformizer K)
    (reg : c.twistForm h+infinityExpansion F/uniformizer K^2+germConst K twist/uniformizer K ∈ (series K).range) (m : ℕ) :
    ∃ ψ : LocalDivision K m →+* LocalDivision K m,
      (∀ a : positionField, ψ (c.onPositions m a)=c.onPositions m a) ∧
      (∀ L ∈ (regularRealization (K := K) m).range, ψ L ∈ (regularRealization (K := K) m).range) ∧
      ψ (c.onOperators m (genericMomentum u h))=reciprocalOrdinary m twist+meromorphicLocal m (infinityExpansion F) := by
  let z := uniformizer K
  let τ := -(infinityExpansion F/z^2)-germConst K twist/z
  have nz : z≠0 := (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) (Meromorphic K))).mpr X_ne_zero
  have un : (u : Ambient)≠0 := by intro e; apply hn; simp [e,positionDerivative]
  have trans : c.twistForm h-τ ∈ (series K).range := by
    have e : c.twistForm h-τ=c.twistForm h+infinityExpansion F/z^2+germConst K twist/z := by dsimp only [τ]; ring
    rw [e]; exact reg
  obtain ⟨ψ,fixed,regular,act⟩ := translated_local_gauge c u⁻¹ h (reciprocal_derivative_ne un hn) 0 τ
    (by simpa only [map_zero,zero_add] using coord) trans m
  refine ⟨ψ,fixed,regular,?_⟩
  have ev : c.onPositions m u⁻¹=localCoordinate K m := by
    have h := congrArg (meromorphicLocal m) coord
    rw [meromorphicGerm_at,uniformizer,meromorphic_series] at h; exact h
  have scalar : -(z^2)*τ=germConst K twist*z+infinityExpansion F := by dsimp only [τ]; field_simp [nz]; ring
  have image := congrArg (meromorphicLocal m) scalar
  simp only [map_mul,map_neg,map_pow,map_add] at image
  simp only [z,uniformizer,meromorphic_series] at image
  change -(localCoordinate K m)^2*meromorphicLocal m τ=meromorphicLocal m (germConst K twist)*localCoordinate K m+
    meromorphicLocal m (infinityExpansion F) at image
  rw [local_reciprocal_momentum c m u h un hn,map_mul,map_neg,map_pow,fixed,ev,act,mul_add,image,reciprocalOrdinary,add_assoc]

#print axioms original_momentum_at_reciprocal_sheet
end
end CubicDescentAssembly

-- DescentProjectiveScalarAction.lean SHA256 525520fb119c4ef3d250ae931ca2e048ea4102b2b40022a6d75e9b77d16b0116

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre Polynomial
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

/-- A scalar realization fixing the constants and differentiating X with
unit commutator differentiates every rational function by the quotient rule. -/
theorem derivative_from_coordinate {L : Type*} [DivisionRing L] (φ : RatFunc K →+* L) (d : L)
    (constant : ∀ a : K, Commute d (φ (RatFunc.C a))) (unit : d*φ RatFunc.X-φ RatFunc.X*d=1)
    (f : RatFunc K) : d*φ f-φ f*d=φ (targetRationalDerivative f) := by
  let rule (p : Polynomial K) := d*φ (targetPolynomial p)-φ (targetPolynomial p)*d=φ (targetPolynomial p.derivative)
  have product (x y : L) : d*(x*y)-(x*y)*d=(d*x-x*d)*y+x*(d*y-y*d) := by noncomm_ring
  have mulRule (p q : Polynomial K) (hp : rule p) (hq : rule q) : rule (p*q) := by
    unfold rule at *
    simp only [derivative_mul,map_mul,map_add,product,hp,hq]
  have scal (a : K) : rule (C a) := by simpa [rule,targetPolynomial] using sub_eq_zero.mpr (constant a).eq
  have lin : rule X := by simpa [rule,targetPolynomial] using unit
  have all (p : Polynomial K) : rule p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      unfold rule at *
      simp only [map_add,mul_add,add_mul]
      rw [← hp,← hq]; abel
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      apply mulRule _ _ (scal a)
      induction n with
      | zero => simpa using scal 1
      | succ n ih => rw [pow_succ]; exact mulRule _ _ ih lin
  let q := targetPolynomial f.denom
  have qn : q≠0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr f.denom_ne_zero
  have prod : f*q=targetPolynomial f.num := ((div_eq_iff qn).mp (RatFunc.num_div_denom f)).symm
  apply mul_right_cancel₀ ((map_ne_zero_iff φ φ.injective).mpr qn)
  calc
    _=(d*(φ f*φ q)-(φ f*φ q)*d)-φ f*(d*φ q-φ q*d) := by noncomm_ring
    _=φ (targetPolynomial f.num.derivative)-φ f*φ (targetPolynomial f.denom.derivative) := by
      rw [← map_mul,prod,all f.num,all f.denom]
    _=_ := by rw [← map_mul,← map_sub,← map_mul,targetRationalDerivative,div_mul_cancel₀ _ qn]

def infinityScalar (m : ℕ) : RatFunc K →+* LocalDivision K m := (meromorphicLocal m).comp infinityExpansion

theorem infinityExpansion_X : infinityExpansion (RatFunc.X : RatFunc K)=(uniformizer K)⁻¹ := by
  rw [← RatFunc.algebraMap_X,infinityExpansion_polynomial,eval₂_X]

theorem infinityExpansion_C (a : K) : infinityExpansion (RatFunc.C a)=germConst K a := by
  rw [← RatFunc.algebraMap_C,infinityExpansion_polynomial,eval₂_C]

private theorem bracket_inverse {L : Type*} [DivisionRing L] (d z : L) (nz : z≠0) :
    d*z⁻¹-z⁻¹*d= -(z⁻¹*(d*z-z*d)*z⁻¹) := by
  simp only [mul_sub,sub_mul,mul_assoc,mul_inv_cancel₀ nz,mul_one,inv_mul_cancel_left₀ nz,neg_sub]

/-- The physical overlap derivative −s²∂s+λs acts on arbitrary original
rational coefficients by the same derivative as the affine chart. -/
theorem reciprocal_scalar_derivative (twist : K) (m : ℕ) (f : RatFunc K) :
    reciprocalOrdinary m twist*infinityScalar m f-infinityScalar m f*reciprocalOrdinary m twist=
      infinityScalar m (targetRationalDerivative f) := by
  let z := localCoordinate K m
  let d := localDerivative K m
  let a := meromorphicLocal m (germConst K twist)
  have nz : z≠0 := localCoordinate_ne_zero _
  have zcomm (t : K) : Commute z (meromorphicLocal m (germConst K t)) := by
    have e := (Commute.all (uniformizer K) (germConst K t)).map (meromorphicLocal m)
    simpa only [uniformizer,meromorphic_series,localCoordinate,z] using e
  apply derivative_from_coordinate
  · intro t
    change Commute (-(z^2)*d+a*z) (meromorphicLocal m (infinityExpansion (RatFunc.C t)))
    rw [infinityExpansion_C]
    have dc : Commute d (meromorphicLocal m (germConst K t)) := by
      change Commute d (meromorphicLocal m (series K (PowerSeries.C t)))
      rw [meromorphic_series]; exact derivative_commute_constant _ _
    exact (((zcomm t).pow_left 2).neg_left.mul_left dc).add_left
      (((Commute.all (germConst K twist) (germConst K t)).map (meromorphicLocal m)).mul_left (zcomm t))
  · change (-(z^2)*d+a*z)*meromorphicLocal m (infinityExpansion RatFunc.X)-
      meromorphicLocal m (infinityExpansion RatFunc.X)*(-(z^2)*d+a*z)=1
    rw [infinityExpansion_X,map_inv₀,uniformizer,meromorphic_series]
    change (-(z^2)*d+a*z)*z⁻¹-z⁻¹*(-(z^2)*d+a*z)=1
    rw [bracket_inverse _ _ nz]
    have comm : d*z-z*d=1 := by
      change CubicPrincipalCoefficient.bracket (seriesEmbedding m (PowerSeries.X : PowerSeries K)) (localDerivative K m)=1
      simpa only [PowerSeries.derivative_X,map_one] using localDerivative_on_series (K := K) m PowerSeries.X
    have dz : (-(z^2)*d+a*z)*z-z*(-(z^2)*d+a*z)= -(z^2) := by
      calc
        _= -(z^2)*(d*z-z*d)+(a*z-z*a)*z := by noncomm_ring
        _=_ := by rw [comm,show a*z=z*a from (zcomm twist).symm.eq]; simp
    rw [dz,pow_two]
    simp [mul_assoc,nz]

/-- The same geometric rational representative of an original target scalar
works under every normalized chart evaluation, finite or reciprocal. -/
theorem original_scalar_under_evaluation {r : K} (hr : Transcendental ℚ r) (u : positionField)
    (tr : Transcendental BaseLine (positionLineEquiv u)) (x : targetPositions u) :
    ∃ G : RatFunc K, ∀ (c : SourceGerm K) (φ : RatFunc K →+* Meromorphic K), c.r=r →
      (∀ t, φ (RatFunc.C t)=germConst K t) → φ RatFunc.X=meromorphicGerm c.onRegular c.onRegular_injective u →
      ∀ m, c.onPositions m (Subfield.inclusion (targetPositions_le u.property) x)=meromorphicLocal m (φ G) := by
  obtain ⟨F,rep,_⟩ := target_function_exists_unique u tr x
  let ι := baseValue r hr
  refine ⟨targetPolynomial (F.num.map ι)/targetPolynomial (F.denom.map ι),?_⟩
  intro c φ cr cs coord m
  subst r
  let val := meromorphicGerm c.onRegular c.onRegular_injective
  have poly (p : Polynomial BaseLine) : φ (targetPolynomial (p.map ι))=p.eval₂ ((germConst K).comp ι) (val u) := by
    have E : (φ.comp targetPolynomial).comp (Polynomial.mapRingHom ι)=Polynomial.eval₂RingHom ((germConst K).comp ι) (val u) := by
      apply Polynomial.ringHom_ext
      · intro a
        change φ (targetPolynomial ((C a).map ι))=_
        rw [map_C,RatFunc.algebraMap_C,cs]; simp
      · change φ (targetPolynomial (X.map ι))=_
        rw [map_X,RatFunc.algebraMap_X,coord]; simp [val]
    exact DFunLike.congr_fun E p
  have H := c.target_function_germ u tr x F rep
  dsimp only at H
  rw [map_div₀,poly,poly,← H,meromorphicGerm_at]; rfl

#print axioms derivative_from_coordinate
#print axioms infinityExpansion_X
#print axioms infinityExpansion_C
#print axioms reciprocal_scalar_derivative
#print axioms original_scalar_under_evaluation
end
end CubicDescentAssembly

-- DescentSamePhysicalRow.lean SHA256 6eff34e241a7b573cb97815666d1835a45f28f61b414e7ad20e0943084f58da1

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre AlgebraicAnalysis OreDivision OreAssociativity
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

private theorem finiteExpansion_C_value (b t : K) : finiteExpansion b (RatFunc.C t)=germConst K t := by
  rw [← RatFunc.algebraMap_C,finiteExpansion_poly]
  change series K ((Polynomial.taylor b (Polynomial.C t) : Polynomial K) : PowerSeries K)=_
  rw [Polynomial.taylor_C,Polynomial.coe_C]; rfl

private theorem finiteExpansion_X_value (b : K) : finiteExpansion b RatFunc.X=series K (PowerSeries.C b+PowerSeries.X) := by
  rw [← RatFunc.algebraMap_X,finiteExpansion_poly]
  change series K ((Polynomial.taylor b Polynomial.X : Polynomial K) : PowerSeries K)=_
  rw [Polynomial.taylor_X,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,add_comm]

private theorem physical_germ_regular (c : SourceGerm K) (P : longitudinal) (m : ℕ) :
    transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P) ∈ (regularRealization (K := K) m).range := by
  obtain ⟨a,j,rep⟩ := regular_at_ramification c.r c.a c.interior m c.S c.T c.ht c.st P
  rw [rep,localOperator]
  apply Subring.sum_mem
  intro i _
  let S := (regularRealization (K := K) m).range
  have coef : seriesEmbedding m (a i) ∈ S := ⟨normalCoefficient _ _,regularRealization_coeff m _⟩
  have deriv : localDerivative K m ∈ S := ⟨normalVariable _,regularRealization_variable m⟩
  exact S.mul_mem coef (S.pow_mem deriv i)

/-- The *same affine polynomial differential operator* gives the finite
physical action and a regular action at the actual reciprocal sheet, with
the physical change ∂z ↦ −s²∂s+λs and z ↦ 1/s. Both actions are ring maps
on the original physical algebra, shared by the two members of a unit pair. -/
theorem same_polynomial_both_physical_charts [IsAlgClosed K] {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (hn : positionDerivative u≠0) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ w : Option K, ∃ a : K, a≠0 ∧ fibreValue N D a=w ∧ fibreIndex N D a=1) →
    ∃ (twist : K) (φ : K → longitudinal →+* LocalDivision K 0) (φinf : longitudinal →+* LocalDivision K 0),
      (∀ P, φinf P ∈ (regularRealization (K := K) 0).range) ∧
      ∀ P : longitudinal, embedChart P ∈ generatedOverParameter u (twistedMomentum u h) →
        ∃ op : Polynomial (Polynomial K),
          (∀ b : K, φ b P=op.eval₂ ((finiteScalar b 0).comp targetPolynomial) (localDerivative K 0)) ∧
          φinf P=op.eval₂ ((infinityScalar 0).comp targetPolynomial) (reciprocalOrdinary 0 twist) := by
  classical
  intro v N D deg simple
  obtain ⟨F,twist,cs,pole,aff,pr,pcoord,preg⟩ := physical_projective_translation hr u h deg simple
  choose φ freg frow using fun b => physical_sheet_action (cs b) u h hn b (finiteExpansion b F) (aff b).2.1 (aff b).2.2 0
  obtain ⟨ψ,fixed,regular,mom⟩ := original_momentum_at_reciprocal_sheet pole u h hn F twist pcoord preg 0
  let chart := (transportRegular 0 pole.S pole.T pole.ht pole.st).comp (operatorGerm pole.r pole.a pole.interior)
  refine ⟨twist,φ,ψ.comp chart,fun P => regular _ (physical_germ_regular pole P 0),?_⟩
  intro P member
  obtain ⟨t,row⟩ := regular_twisted_expression P u.property h.property hn member
  choose G spec using fun i => original_scalar_under_evaluation hr u (position_transcendental u deg) (t.coeff i)
  obtain ⟨p,normal⟩ := ordinary_row_for_shift F G t.natDegree
  have common (b : K) : p.eval₂ (finiteScalar b 0) (localDerivative K 0)=φ b P := by
    rw [normal 0 _ _ (fun f => finite_scalar_derivative f b 0),frow b P t row,Polynomial.eval₂_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    have eqn := spec i (cs b) (finiteExpansion b) (aff b).1 (finiteExpansion_C_value b)
      ((finiteExpansion_X_value b).trans (aff b).2.1.symm) 0
    change finiteScalar b 0 (G i)*_= (cs b).onPositions 0 _*_
    rw [eqn]; rfl
  obtain ⟨op,rep⟩ := polynomial_row_of_finite_regular p (fun b => by
    rw [Polynomial.eval₂_map]; change p.eval₂ (finiteScalar b 0) (localDerivative K 0) ∈ _; rw [common]; exact freg b P)
  refine ⟨op,fun b => ?_,?_⟩
  · rw [← Polynomial.eval₂_map,rep,common]
  have val : infinityExpansion RatFunc.X=meromorphicGerm pole.onRegular pole.onRegular_injective u := by
    rw [map_inv₀] at pcoord
    rw [infinityExpansion_X,← pcoord,inv_inv]
  change ψ (transportRegular _ _ _ _ _ (operatorGerm _ _ _ P)) = _
  rw [← Polynomial.eval₂_map,rep,normal 0 _ _ (reciprocal_scalar_derivative twist 0),
    pole.realize_prescribed_row 0 P u h t row,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,fixed,mom,spec i pole infinityExpansion pr infinityExpansion_C val 0]; rfl

#print axioms same_polynomial_both_physical_charts
end
end CubicDescentAssembly

-- DescentReverseNormal.lean SHA256 67827722c7680fc2e8a754cb1959230dc54fe8075b4be463a722a21d5dd718a4

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicRamification CubicScaledOre Polynomial
open AlgebraicAnalysis OreDivision OreAssociativity
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def linearLeft (A B : RatFunc K) (p : Polynomial (RatFunc K)) : Polynomial (RatFunc K) :=
  ∑ i ∈ p.support, (monomial (i+1) (A*p.coeff i) + monomial i (A*targetRationalDerivative (p.coeff i)+B*p.coeff i))

private theorem linearLeft_eval {L : Type*} [Ring L] (A B : RatFunc K) (p : Polynomial (RatFunc K))
    (φ : RatFunc K →+* L) (d : L) (rule : ∀ f, d*φ f-φ f*d=φ (targetRationalDerivative f)) :
    (linearLeft A B p).eval₂ φ d=(φ A*d+φ B)*p.eval₂ φ d := by
  rw [linearLeft,eval₂_finsetSum,eval₂_eq_sum,Polynomial.sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_add,eval₂_monomial,eval₂_monomial,map_add,map_mul,map_mul,map_mul,pow_succ',← rule]
  noncomm_ring

private def linearPower (A B : RatFunc K) : ℕ → Polynomial (RatFunc K)
  | 0 => 1
  | n+1 => linearLeft A B (linearPower A B n)

private theorem linearPower_eval {L : Type*} [Ring L] (A B : RatFunc K) (n : ℕ)
    (φ : RatFunc K →+* L) (d : L) (rule : ∀ f, d*φ f-φ f*d=φ (targetRationalDerivative f)) :
    (linearPower A B n).eval₂ φ d=(φ A*d+φ B)^n := by
  induction n with
  | zero => simp [linearPower]
  | succ n ih => rw [linearPower,linearLeft_eval _ _ _ _ _ rule,ih,pow_succ']

def reversedRow (twist : K) (op : Polynomial (Polynomial K)) : Polynomial (RatFunc K) :=
  ∑ i ∈ op.support, (invertTarget (targetPolynomial (op.coeff i))) •
    linearPower (-(RatFunc.X : RatFunc K)^2) (RatFunc.C twist*RatFunc.X) i

theorem reversedRow_eval {L : Type*} [Ring L] (twist : K) (op : Polynomial (Polynomial K))
    (φ : RatFunc K →+* L) (d : L) (rule : ∀ f, d*φ f-φ f*d=φ (targetRationalDerivative f)) :
    (reversedRow twist op).eval₂ φ d=op.eval₂ ((φ.comp invertTarget).comp targetPolynomial)
      (-(φ RatFunc.X)^2*d+φ (RatFunc.C twist)*φ RatFunc.X) := by
  rw [reversedRow,eval₂_finsetSum,eval₂_eq_sum,Polynomial.sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_smul,linearPower_eval _ _ _ _ _ rule,map_neg,map_pow,map_mul]; rfl

private theorem finite_X (b : K) (m : ℕ) : finiteScalar b m RatFunc.X=
    seriesEmbedding m (PowerSeries.C b+PowerSeries.X) := by
  change meromorphicLocal m ((finiteExpansion b) RatFunc.X)=_
  rw [← RatFunc.algebraMap_X,finiteExpansion_poly,meromorphic_series]
  change seriesEmbedding m ((Polynomial.taylor b Polynomial.X : Polynomial K) : PowerSeries K)=_
  rw [Polynomial.taylor_X,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,add_comm]

private theorem finite_C (b a : K) (m : ℕ) : finiteScalar b m (RatFunc.C a)=seriesEmbedding m (PowerSeries.C a) := by
  change meromorphicLocal m ((finiteExpansion b) (RatFunc.C a))=_
  rw [← RatFunc.algebraMap_C,finiteExpansion_poly,meromorphic_series]
  change seriesEmbedding m ((Polynomial.taylor b (Polynomial.C a) : Polynomial K) : PowerSeries K)=_
  rw [Polynomial.taylor_C,Polynomial.coe_C]

private theorem finite_invert (m : ℕ) : (finiteScalar (0 : K) m).comp invertTarget=infinityScalar m :=
  RingHom.ext (fun _ => rfl)

private theorem reciprocal_at_zero (m : ℕ) (twist : K) :
    -(finiteScalar 0 m RatFunc.X)^2*localDerivative K m+finiteScalar 0 m (RatFunc.C twist)*finiteScalar 0 m RatFunc.X=
      reciprocalOrdinary m twist := by
  simp only [reciprocalOrdinary,finite_X,finite_C,map_zero,zero_add,localCoordinate,germConst,RingHom.comp_apply,meromorphic_series]

private theorem reversed_polynomial_regular (b : K) (bn : b≠0) (p : Polynomial K) (m : ℕ) :
    finiteScalar b m (invertTarget (targetPolynomial p)) ∈ (regularRealization (K := K) m).range := by
  let S := (regularRealization (K := K) m).range
  have cf (f : PowerSeries K) : seriesEmbedding m f ∈ S := ⟨normalCoefficient _ _,regularRealization_coeff m _⟩
  have variable_mem : finiteScalar b m (invertTarget RatFunc.X) ∈ S := by
    rw [invertTarget_X,map_inv₀,finite_X]
    let x := PowerSeries.C b+PowerSeries.X
    have id := congrArg (seriesEmbedding m) (PowerSeries.mul_inv_cancel x (by simpa [x] using bn))
    rw [map_mul,map_one] at id
    have nz : seriesEmbedding m x≠0 := left_ne_zero_of_mul (id ▸ one_ne_zero)
    have inv : (seriesEmbedding m x)⁻¹=seriesEmbedding m x⁻¹ := by apply mul_left_cancel₀ nz; rw [mul_inv_cancel₀ nz,id]
    rw [show _ = _ from inv]; exact cf _
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact S.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,
      map_mul,map_pow,invertTarget_C,map_mul,map_pow,finite_C]
    exact S.mul_mem (cf _) (S.pow_mem variable_mem _)

/-- The transformed Laurent expression is already ordinary off zero. If
its physical reciprocal action is also regular at zero, every ordinary
coefficient is polynomial, giving the second finite target operator. -/
theorem finite_reciprocal_form (twist : K) (op : Polynomial (Polynomial K)) [IsAlgClosed K]
    (reg : op.eval₂ ((infinityScalar 0).comp targetPolynomial) (reciprocalOrdinary 0 twist) ∈
      (regularRealization (K := K) 0).range) :
    ∃ q : Polynomial (Polynomial K), q.map targetPolynomial=reversedRow twist op := by
  apply polynomial_row_of_finite_regular
  intro b
  rw [eval₂_map]
  change (reversedRow twist op).eval₂ (finiteScalar b 0) (localDerivative K 0) ∈ _
  rw [reversedRow_eval _ _ _ _ (fun f => finite_scalar_derivative f b 0)]
  by_cases bz : b=0
  · subst b
    rw [finite_invert,reciprocal_at_zero]
    exact reg
  · let S := (regularRealization (K := K) 0).range
    have cf (f : PowerSeries K) : seriesEmbedding 0 f ∈ S := ⟨normalCoefficient _ _,regularRealization_coeff 0 _⟩
    have dx : localDerivative K 0 ∈ S := ⟨normalVariable _,regularRealization_variable 0⟩
    have var : finiteScalar b 0 RatFunc.X ∈ S := finite_X b 0 ▸ cf _
    have con : finiteScalar b 0 (RatFunc.C twist) ∈ S := finite_C b twist 0 ▸ cf _
    have regular := S.add_mem (S.mul_mem (S.neg_mem (S.pow_mem var 2)) dx) (S.mul_mem con var)
    rw [eval₂_eq_sum_range]
    apply S.sum_mem
    intro i _
    exact S.mul_mem (reversed_polynomial_regular b bz (op.coeff i) 0) (S.pow_mem regular i)

open CubicComponentBalance.Chart.SourceGerm in
/-- Original simple-sheet geometry gives two polynomial normal forms,
related by the exact reciprocal differential substitution and realized by
shared ring maps on the physical algebra. -/
theorem physical_projective_operator_forms [IsAlgClosed K] {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (hn : positionDerivative u≠0) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ w : Option K, ∃ a : K, a≠0 ∧ fibreValue N D a=w ∧ fibreIndex N D a=1) →
    ∃ (twist : K) (φ : longitudinal →+* LocalDivision K 0) (ψ : longitudinal →+* LocalDivision K 0),
      ∀ P : longitudinal, embedChart P ∈ generatedOverParameter u (twistedMomentum u h) →
        ∃ op rev : Polynomial (Polynomial K), rev.map targetPolynomial=reversedRow twist op ∧
          φ P=op.eval₂ ((finiteScalar 0 0).comp targetPolynomial) (localDerivative K 0) ∧
          ψ P=rev.eval₂ ((finiteScalar 0 0).comp targetPolynomial) (localDerivative K 0) := by
  intro v N D deg simple
  obtain ⟨twist,φ,ψ,regular,rows⟩ := same_polynomial_both_physical_charts hr u h hn deg simple
  refine ⟨twist,φ 0,ψ,?_⟩
  intro P member
  obtain ⟨op,aff,pole⟩ := rows P member
  obtain ⟨rev,rep⟩ := finite_reciprocal_form twist op (pole ▸ regular P)
  refine ⟨op,rev,rep,aff 0,?_⟩
  rw [← eval₂_map,rep,reversedRow_eval _ _ _ _ (fun f => finite_scalar_derivative f 0 0),
    finite_invert,reciprocal_at_zero,pole]

#print axioms physical_projective_operator_forms
#print axioms reversedRow_eval
#print axioms finite_reciprocal_form
end
end CubicDescentAssembly
