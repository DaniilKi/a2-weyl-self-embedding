-- Generated from the physical operator sources by pack_cyclic.py operators.
import DescentChartsBatch
import CubicRegularFunctionAction
import CubicTargetFunction
import Mathlib.FieldTheory.RatFunc.AsPolynomial

-- DescentTranslatedPhysicalRows.lean SHA256 dab1af370187118e1346a59c2c44a7ed283b001fbe1d26aaf027208bafb04358

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre PowerSeries AlgebraicAnalysis OreDivision OreAssociativity
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

/-- A single map carries every physical operator into ordinary finite
differential operators on the selected simple sheet. For every original
target row it computes the action using the *prescribed* target translation. -/
theorem physical_sheet_action (c : SourceGerm K) (u h : positionField)
    (hn : positionDerivative u≠0) (b : K) (τ : Meromorphic K)
    (coord : meromorphicGerm c.onRegular c.onRegular_injective u=series K (C b+X))
    (residual : c.twistForm h-τ ∈ (series K).range) (m : ℕ) :
    ∃ φ : longitudinal →+* LocalDivision K m,
      (∀ P, φ P ∈ (regularRealization (K := K) m).range) ∧
      ∀ (P : longitudinal) (p : Polynomial (targetPositions u)),
        embedChart P=∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i →
        φ P=p.eval₂ ((c.onPositions m).comp (Subfield.inclusion (targetPositions_le u.property)))
          (localDerivative K m+meromorphicLocal m τ) := by
  obtain ⟨R,res⟩ := residual
  have jac : (derivative c.S).subst c.T * derivative c.T = 1 := by
    rw [← derivative_subst c.ht,c.st,derivative_X]
  have recover : c.jacobian m * meromorphicLocal m (c.twistForm h) = c.onPositions m h := by
    rw [twistForm,map_mul,meromorphic_series,meromorphicGerm_at,jacobian,← mul_assoc,← map_mul,jac,map_one,one_mul]
    rfl
  have du := c.translated_jacobian m 1 u b (by simpa only [pow_one] using coord)
  obtain ⟨g,gu,action⟩ := c.regular_gauge_of_jacobian m 1 (by decide) u h hn du R τ (by
    rw [← recover,sub_eq_iff_eq_add.mp res.symm,map_add,meromorphic_series]; simp)
  have plain := target_scaled_relation (K := K) m 1 (by decide) (0 : PowerSeries K)
  simp at plain
  rw [plain] at action
  let G := seriesEmbedding m g
  have gn : g≠0 := by intro e; simp [e] at gu
  have nz : G≠0 := (map_ne_zero_iff _ (seriesEmbedding_injective m)).mpr gn
  let conj : LocalDivision K m →+* LocalDivision K m := {
    toFun := fun a => G*a*G⁻¹
    map_one' := by simp [nz]
    map_mul' := by intro a b; simp only [mul_assoc,inv_mul_cancel_left₀ nz]
    map_zero' := by simp
    map_add' := by intro a b; simp [mul_add,add_mul] }
  let chart := (transportRegular m c.S c.T c.ht c.st).comp (operatorGerm c.r c.a c.interior)
  refine ⟨conj.comp chart,?_,?_⟩
  · intro P
    apply regular_gauge_member m g gu
    obtain ⟨a,j,rep⟩ := regular_at_ramification c.r c.a c.interior m c.S c.T c.ht c.st P
    rw [RingHom.comp_apply,rep,localOperator]
    apply Subring.sum_mem
    intro i _
    let S := (regularRealization (K := K) m).range
    have coef : seriesEmbedding m (a i) ∈ S := ⟨normalCoefficient _ _,regularRealization_coeff m _⟩
    have deriv : localDerivative K m ∈ S := ⟨normalVariable _,regularRealization_variable m⟩
    exact S.mul_mem coef (S.pow_mem deriv i)
  · intro P p row
    have fixed (a : positionField) : conj (c.onPositions m a)=c.onPositions m a := by
      have comm := (Commute.all (series K g) (meromorphicGerm c.onRegular c.onRegular_injective a)).map (meromorphicLocal m)
      rw [meromorphic_series,meromorphicGerm_at] at comm
      change Commute (seriesEmbedding m g) (c.onPositions m a) at comm
      change seriesEmbedding m g * c.onPositions m a * G⁻¹ = _
      rw [comm.eq,mul_inv_cancel_right₀ nz]
    have changed : conj (c.onOperators m (genericMomentum u h))=localDerivative K m+meromorphicLocal m τ := by
      change seriesEmbedding m g * c.onOperators m _ * G⁻¹ = _
      rw [action,mul_inv_cancel_right₀ nz]
    change conj (transportRegular _ _ _ _ _ (operatorGerm _ _ _ P)) = _
    rw [c.realize_prescribed_row m P u h p row,map_sum,Polynomial.eval₂_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_pow,fixed,changed]; rfl

/-- One rational F works for the full regular physical algebra, including
both members of any unit pair. Every member of the original target field
has one rational row, independent of the point where it is evaluated. -/
theorem physical_common_finite_rows [IsAlgClosed K] {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (hn : positionDerivative u≠0) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ b : K, ∃ a : K, a≠0 ∧ fibreValue N D a=some b ∧ fibreIndex N D a=1) →
    ∃ (F : RatFunc K) (c : K → SourceGerm K) (φ : K → longitudinal →+* LocalDivision K 0),
      (∀ b, (c b).r=r ∧ meromorphicGerm (c b).onRegular (c b).onRegular_injective u=series K (C b+X)) ∧
      (∀ b P, φ b P ∈ (regularRealization (K := K) 0).range) ∧
      ∀ P : longitudinal, embedChart P ∈ generatedOverParameter u (twistedMomentum u h) →
        ∃ p : Polynomial (targetPositions u),
          (embedChart P=∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i) ∧
          ∀ b, φ b P=p.eval₂ (((c b).onPositions 0).comp (Subfield.inclusion (targetPositions_le u.property)))
            (localDerivative K 0+meromorphicLocal 0 (finiteExpansion b F)) := by
  intro v N D deg simple
  obtain ⟨F,c,reg⟩ := simple_sheets_common_translation hr u h deg simple
  choose φ regs rows using fun b => physical_sheet_action (c b) u h hn b (finiteExpansion b F)
    (reg b).2.1 (reg b).2.2 0
  refine ⟨F,c,φ,fun b => ⟨(reg b).1,(reg b).2.1⟩,regs,?_⟩
  intro P hp
  obtain ⟨p,row⟩ := regular_twisted_expression P u.property h.property hn hp
  exact ⟨p,row,fun b => rows b P p row⟩

#print axioms physical_sheet_action
#print axioms physical_common_finite_rows
end
end CubicDescentAssembly

-- DescentRegularCoefficients.lean SHA256 90f37b8fca8b5276e9a09ae691c1ea5e28a93f281e80ee330f88c8ed0d815854

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicRamification CubicScaledOre
open AlgebraicAnalysis OreDivision OreAssociativity Polynomial CubicPrincipalCoefficient
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- In a fixed ordinary parameter the meromorphic normal coefficients are
unique. Iterated commutation extracts the highest coefficient. -/
theorem ordinary_meromorphic_injective (m : ℕ) :
    Function.Injective (eval₂AddMonoidHom (meromorphicLocal (K := K) m) (localDerivative K m)) := by
  letI : CharZero (LocalDivision K m) := charZero_of_injective_ringHom
    (f := (seriesEmbedding m).comp (PowerSeries.C (R := K))) ((seriesEmbedding_injective m).comp PowerSeries.C_injective)
  apply (injective_iff_map_eq_zero _).mpr
  intro p h
  by_contra pn
  change p.eval₂ (meromorphicLocal m) (localDerivative K m)=0 at h
  have H := congrArg (diff (localCoordinate K m) p.natDegree) h
  have fixed (a : Meromorphic K) : Commute (meromorphicLocal m a) (localCoordinate K m) := by
    have eqn := (Commute.all a (uniformizer K)).map (meromorphicLocal m)
    simpa only [uniformizer,meromorphic_series,localCoordinate] using eqn
  have unit : bracket (localCoordinate K m) (localDerivative K m)=1 := by
    change bracket (seriesEmbedding m (PowerSeries.X : PowerSeries K)) (localDerivative K m)=1
    simpa only [PowerSeries.derivative_X,map_one] using localDerivative_on_series (K := K) m PowerSeries.X
  rw [eval₂_eq_sum_range,principal _ _ 1 unit (sub_eq_zero.mpr (Commute.one_left _).eq) _
    (fun i => sub_eq_zero.mpr (fixed _).eq),map_zero,one_pow,nsmul_eq_mul,mul_one] at H
  exact mul_ne_zero ((map_ne_zero_iff _ (meromorphicLocal (K := K) m).injective).mpr (leadingCoeff_ne_zero.mpr pn))
    (by exact_mod_cast Nat.factorial_ne_zero p.natDegree) H

/-- Regularity of an entire finite meromorphic differential operator in the
ordinary chart forces regularity of every coefficient, including order zero. -/
theorem coefficients_of_ordinary_regular (m : ℕ) (p : Polynomial (Meromorphic K))
    (reg : p.eval₂ (meromorphicLocal m) (localDerivative K m) ∈ (regularRealization (K := K) m).range) :
    ∃ q : Polynomial (PowerSeries K), q.map (series K)=p := by
  obtain ⟨op,hop⟩ := reg
  obtain ⟨q,rfl⟩ := normalForm_surjective _ op
  refine ⟨q,ordinary_meromorphic_injective m ?_⟩
  change (q.map (series K)).eval₂ (meromorphicLocal m) (localDerivative K m)=_
  rw [eval₂_map]
  have scalars : (meromorphicLocal (K := K) m).comp (series K) = seriesEmbedding m :=
    RingHom.ext (meromorphic_series m)
  rw [scalars]
  change oreLift _ _ (normalForm _ q)=_ at hop
  rw [oreLift_normalForm] at hop
  change q.eval₂ (seriesEmbedding m) (localDerivative K m)=p.eval₂ (meromorphicLocal m) (localDerivative K m)
  rw [eval₂_eq_sum]
  exact hop

/-- A single target rational row with ordinary regular action at every
finite geometric value has a finite polynomial differential expression. -/
theorem polynomial_row_of_finite_regular [IsAlgClosed K] (p : Polynomial (RatFunc K))
    (regular : ∀ b : K, (p.map (finiteExpansion b)).eval₂ (meromorphicLocal 0) (localDerivative K 0) ∈
      (regularRealization (K := K) 0).range) :
    ∃ q : Polynomial (Polynomial K), q.map (algebraMap _ (RatFunc K))=p := by
  classical
  have polynomial (i : ℕ) : ∃ c : Polynomial K, algebraMap _ (RatFunc K) c=p.coeff i := by
    apply polynomial_of_finite_regular
    intro b
    obtain ⟨q,eqn⟩ := coefficients_of_ordinary_regular 0 _ (regular b)
    refine ⟨q.coeff i,?_⟩
    simpa only [coeff_map] using congrArg (fun l : Polynomial (Meromorphic K) => l.coeff i) eqn
  choose c hc using polynomial
  refine ⟨∑ i ∈ p.support, monomial i (c i),?_⟩
  simp only [Polynomial.map_sum,Polynomial.map_monomial,hc]
  exact p.sum_monomial_eq

#print axioms ordinary_meromorphic_injective
#print axioms coefficients_of_ordinary_regular
#print axioms polynomial_row_of_finite_regular
end
end CubicDescentAssembly

-- DescentTargetSpecialization.lean SHA256 490c86abb5035ee6aa4c1b8776a81ed07d7823ec57218e5ed13468c7686614dc

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

def finiteScalar (b : K) (m : ℕ) : RatFunc K →+* LocalDivision K m := (meromorphicLocal m).comp (finiteExpansion b)

private theorem finite_polynomial_specialization {k : Type*} [Field k] (ι : k →+* K) (b : K) (p : Polynomial k) :
    finiteExpansion b (algebraMap _ (RatFunc K) (p.map ι))=
      p.eval₂ ((germConst K).comp ι) (series K (PowerSeries.C b+PowerSeries.X)) := by
  rw [finiteExpansion_poly]
  let f := ((series K).comp (polynomialAt b)).comp (Polynomial.mapRingHom ι)
  let g := Polynomial.eval₂RingHom ((germConst K).comp ι) (series K (PowerSeries.C b+PowerSeries.X))
  have eqn : f=g := by
    apply Polynomial.ringHom_ext
    · intro a
      change series K ((Polynomial.taylor b ((Polynomial.C a).map ι) : Polynomial K) : PowerSeries K)=_
      rw [Polynomial.map_C,Polynomial.taylor_C,Polynomial.coe_C]
      simp [g,germConst]
    · change series K ((Polynomial.taylor b (Polynomial.X.map ι) : Polynomial K) : PowerSeries K)=_
      rw [Polynomial.map_X,Polynomial.taylor_X,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C]
      simp [g,add_comm]
  exact DFunLike.congr_fun eqn p

/-- A *single* rational function over the geometric constants realizes the
given original target coefficient at every normalized finite physical sheet. -/
theorem physical_coefficient_specialization {r : K} (hr : Transcendental ℚ r) (u : positionField)
    (tr : Transcendental BaseLine (positionLineEquiv u)) (x : targetPositions u) :
    ∃ G : RatFunc K, ∀ (c : SourceGerm K) (b : K), c.r=r →
      meromorphicGerm c.onRegular c.onRegular_injective u=series K (PowerSeries.C b+PowerSeries.X) →
      ∀ m : ℕ, c.onPositions m (Subfield.inclusion (targetPositions_le u.property) x)=finiteScalar b m G := by
  obtain ⟨F,rep,_⟩ := target_function_exists_unique u tr x
  let ι := baseValue r hr
  refine ⟨algebraMap _ (RatFunc K) (F.num.map ι) / algebraMap _ (RatFunc K) (F.denom.map ι),?_⟩
  intro c b cr coord m
  subst r
  have H := c.target_function_germ u tr x F rep
  dsimp only at H
  rw [coord] at H
  change c.onPositions m _=(meromorphicLocal m) ((finiteExpansion b) (_/_))
  rw [map_div₀,finite_polynomial_specialization,finite_polynomial_specialization,← H,meromorphicGerm_at]
  rfl

abbrev targetPolynomial {K : Type*} [Field K] := algebraMap (Polynomial K) (RatFunc K)

/-- The quotient rule in reduced numerator/denominator coordinates. -/
def targetRationalDerivative (f : RatFunc K) : RatFunc K :=
  (targetPolynomial f.num.derivative-f*targetPolynomial f.denom.derivative)/targetPolynomial f.denom

private theorem finite_poly_derivative (p : Polynomial K) (b : K) (m : ℕ) :
    localDerivative K m * finiteScalar b m (targetPolynomial p)-
      finiteScalar b m (targetPolynomial p)*localDerivative K m=finiteScalar b m (targetPolynomial p.derivative) := by
  have coeff (q : Polynomial K) : finiteScalar b m (targetPolynomial q)=seriesEmbedding m (polynomialAt b q) := by
    change meromorphicLocal m ((finiteExpansion b) (algebraMap _ _ q))=_
    rw [finiteExpansion_poly,meromorphic_series]
  rw [coeff,coeff]
  have action := localDerivative_on_series m (polynomialAt b p)
  change localDerivative K m * seriesEmbedding m _-seriesEmbedding m _*localDerivative K m=_ at action
  rw [action]
  congr 1
  change PowerSeries.derivative ((p.comp (Polynomial.X+Polynomial.C b) : Polynomial K) : PowerSeries K) = _
  simp [PowerSeries.derivative_coe,Polynomial.derivative_comp,polynomialAt,Polynomial.taylor]
  rfl

/-- The ordinary local derivative on *each* physical finite target chart
realizes the same derivative of the global rational coefficient. -/
theorem finite_scalar_derivative (f : RatFunc K) (b : K) (m : ℕ) :
    localDerivative K m * finiteScalar b m f - finiteScalar b m f * localDerivative K m=
      finiteScalar b m (targetRationalDerivative f) := by
  let φ := finiteScalar b m
  let d := localDerivative K m
  let q := targetPolynomial f.denom
  have qn : q≠0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr f.denom_ne_zero
  have prod : f*q=targetPolynomial f.num := ((div_eq_iff qn).mp (RatFunc.num_div_denom f)).symm
  apply mul_right_cancel₀ ((map_ne_zero_iff φ φ.injective).mpr qn)
  change (d*φ f-φ f*d)*φ q=φ (targetRationalDerivative f)*φ q
  calc
    _=(d*(φ f*φ q)-(φ f*φ q)*d)-φ f*(d*φ q-φ q*d) := by noncomm_ring
    _=φ (targetPolynomial f.num.derivative)-φ f*φ (targetPolynomial f.denom.derivative) := by
      rw [← map_mul,prod,finite_poly_derivative,finite_poly_derivative]
    _=_ := by rw [← map_mul,← map_sub,← map_mul,targetRationalDerivative,div_mul_cancel₀ _ qn]

#print axioms physical_coefficient_specialization
#print axioms finite_scalar_derivative
end
end CubicDescentAssembly

-- DescentAffineNormal.lean SHA256 7a39f9d4c98f1ea290fb5c56597a5edc0c4dcc450533730d8dbf2b03a5e7d9d2

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre Polynomial
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

/-- Left multiplication by ∂+F in ordinary normal order. The Leibniz term
differentiates the rational coefficient that is to the right of ∂. -/
private def shiftedLeft (F : RatFunc K) (p : Polynomial (RatFunc K)) : Polynomial (RatFunc K) :=
  ∑ i ∈ p.support, (monomial (i+1) (p.coeff i) + monomial i (targetRationalDerivative (p.coeff i)+F*p.coeff i))

private theorem shiftedLeft_eval {L : Type*} [DivisionRing L] (F : RatFunc K) (p : Polynomial (RatFunc K))
    (φ : RatFunc K →+* L) (d : L) (leibniz : ∀ f, d*φ f-φ f*d=φ (targetRationalDerivative f)) :
    (shiftedLeft F p).eval₂ φ d=(d+φ F)*p.eval₂ φ d := by
  rw [shiftedLeft,eval₂_finsetSum,eval₂_eq_sum,Polynomial.sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_add,eval₂_monomial,eval₂_monomial,map_add,map_mul,pow_succ']
  have move := leibniz (p.coeff i)
  change φ (p.coeff i)*(d*d^i)+(φ (targetRationalDerivative (p.coeff i))+φ F*φ (p.coeff i))*d^i=
    (d+φ F)*(φ (p.coeff i)*d^i)
  rw [← move]
  noncomm_ring

private def shiftedPower (F : RatFunc K) : ℕ → Polynomial (RatFunc K)
  | 0 => 1
  | n+1 => shiftedLeft F (shiftedPower F n)

private theorem shiftedPower_eval {L : Type*} [DivisionRing L] (F : RatFunc K) (n : ℕ)
    (φ : RatFunc K →+* L) (d : L) (leibniz : ∀ f, d*φ f-φ f*d=φ (targetRationalDerivative f)) :
    (shiftedPower F n).eval₂ φ d=(d+φ F)^n := by
  induction n with
  | zero => simp [shiftedPower]
  | succ n ih => rw [shiftedPower,shiftedLeft_eval _ _ _ _ leibniz,ih,pow_succ']

/-- One rational ordinary normal polynomial realizes an arbitrary finite
shifted row in *all* finite target charts. -/
theorem ordinary_row_for_shift (F : RatFunc K) (a : ℕ → RatFunc K) (n : ℕ) :
    ∃ p : Polynomial (RatFunc K), ∀ (m : ℕ) (φ : RatFunc K →+* LocalDivision K m) (d : LocalDivision K m),
      (∀ f, d*φ f-φ f*d=φ (targetRationalDerivative f)) →
      p.eval₂ φ d=∑ i ∈ Finset.range (n+1), φ (a i)*(d+φ F)^i := by
  refine ⟨∑ i ∈ Finset.range (n+1), (a i) • shiftedPower F i,?_⟩
  intro m φ d leibniz
  rw [eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_smul,shiftedPower_eval _ _ _ _ leibniz]

/-- For the actual physical pair, simple sheets over all finite target
values give one polynomial target differential operator per field member,
with the same local ring maps for every operator and for their products. -/
theorem physical_affine_polynomial_operators [IsAlgClosed K] {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (hn : positionDerivative u≠0) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ b : K, ∃ a : K, a≠0 ∧ fibreValue N D a=some b ∧ fibreIndex N D a=1) →
    ∃ φ : K → longitudinal →+* LocalDivision K 0, ∀ P : longitudinal,
      embedChart P ∈ generatedOverParameter u (twistedMomentum u h) →
      ∃ op : Polynomial (Polynomial K), ∀ b : K, φ b P=
        op.eval₂ ((finiteScalar b 0).comp targetPolynomial) (localDerivative K 0) := by
  intro v N D deg simple
  obtain ⟨F,c,φ,coord,regs,rows⟩ := physical_common_finite_rows hr u h hn deg simple
  refine ⟨φ,?_⟩
  intro P member
  obtain ⟨t,_,row⟩ := rows P member
  choose a spec using fun i => physical_coefficient_specialization hr u (position_transcendental u deg) (t.coeff i)
  obtain ⟨p,normal⟩ := ordinary_row_for_shift F a t.natDegree
  have same (b : K) : p.eval₂ (finiteScalar b 0) (localDerivative K 0)=φ b P := by
    rw [normal 0 _ _ (fun f => finite_scalar_derivative f b 0),row,eval₂_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [← spec i (c b) b (coord b).1 (coord b).2 0]; rfl
  obtain ⟨op,eqn⟩ := polynomial_row_of_finite_regular p (fun b => by
    rw [eval₂_map]; change p.eval₂ (finiteScalar b 0) (localDerivative K 0) ∈ _; rw [same]; exact regs b P)
  refine ⟨op,fun b => ?_⟩
  rw [← eval₂_map,eqn,same]

#print axioms ordinary_row_for_shift
#print axioms physical_affine_polynomial_operators
end
end CubicDescentAssembly

-- DescentPhysicalOverlap.lean SHA256 ed088bbc79f3ab41de23ada1dc326db14c165f742b8d3371ced0eb6f91cdb2e3

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

private theorem inverse_position_transcendental : Transcendental K ((RatFunc.X : RatFunc K)⁻¹) :=
  fun alg => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp alg)

def invertTarget : RatFunc K →+* RatFunc K :=
  (IntermediateField.adjoin K ({(RatFunc.X : RatFunc K)⁻¹} : Set (RatFunc K))).toSubfield.subtype.comp
    (RatFunc.algEquivOfTranscendental _ inverse_position_transcendental).toRingHom

theorem invertTarget_X : invertTarget (RatFunc.X : RatFunc K)=RatFunc.X⁻¹ := RatFunc.algEquivOfTranscendental_X ..

theorem invertTarget_C (a : K) : invertTarget (RatFunc.C a)=RatFunc.C a := by
  change ((RatFunc.algEquivOfTranscendental _ inverse_position_transcendental (algebraMap K (RatFunc K) a) :
    IntermediateField.adjoin K ({(RatFunc.X : RatFunc K)⁻¹} : Set (RatFunc K))) : RatFunc K)=_
  rw [AlgEquiv.commutes]; rfl

def infinityExpansion : RatFunc K →+* Meromorphic K := (finiteExpansion 0).comp invertTarget

theorem infinityExpansion_polynomial (p : Polynomial K) :
    infinityExpansion (algebraMap _ (RatFunc K) p)=p.eval₂ (germConst K) (uniformizer K)⁻¹ := by
  let f : Polynomial K →+* Meromorphic K := infinityExpansion.comp (algebraMap _ _)
  let g := Polynomial.eval₂RingHom (germConst K) (uniformizer K)⁻¹
  have eqn : f=g := by
    apply Polynomial.ringHom_ext
    · intro a
      change finiteExpansion 0 (invertTarget ((algebraMap _ (RatFunc K)) (Polynomial.C a)))=_
      rw [RatFunc.algebraMap_C,invertTarget_C,← RatFunc.algebraMap_C,finiteExpansion_poly]
      change series K ((Polynomial.taylor (0 : K) (Polynomial.C a) : Polynomial K) : PowerSeries K)=_
      simp [g,germConst]
    · change finiteExpansion 0 (invertTarget ((algebraMap _ (RatFunc K)) Polynomial.X))=_
      rw [RatFunc.algebraMap_X,invertTarget_X,map_inv₀,← RatFunc.algebraMap_X,finiteExpansion_poly]
      change (series K ((Polynomial.taylor (0 : K) Polynomial.X : Polynomial K) : PowerSeries K))⁻¹=_
      simp [g,uniformizer]
  exact DFunLike.congr_fun eqn p

/-- If every projective geometric target value has a simple physical sheet,
one rational scalar translation covers both charts. The residue parameter
has the sign of E ↦ λ−s∂s, including at irregular poles of the source twist. -/
theorem physical_projective_translation [IsAlgClosed K] {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ w : Option K, ∃ a : K, a≠0 ∧ fibreValue N D a=w ∧ fibreIndex N D a=1) →
    ∃ (F : RatFunc K) (twist : K) (sheet : K → SourceGerm K) (pole : SourceGerm K),
      (∀ b : K, (sheet b).r=r ∧ meromorphicGerm (sheet b).onRegular (sheet b).onRegular_injective u=
        series K (PowerSeries.C b+PowerSeries.X) ∧ (sheet b).twistForm h-finiteExpansion b F ∈ (series K).range) ∧
      pole.r=r ∧ meromorphicGerm pole.onRegular pole.onRegular_injective u⁻¹=uniformizer K ∧
      pole.twistForm h+infinityExpansion F/uniformizer K^2+germConst K twist/uniformizer K ∈ (series K).range := by
  intro v N D deg simple
  obtain ⟨F,sheet,ordinary⟩ := simple_sheets_common_translation hr u h deg (fun b => simple (some b))
  obtain ⟨a,an,inf,ix⟩ := simple none
  obtain ⟨pole,cr,ca,reg⟩ := simple_physical_coordinate hr an u deg ix
  have coord : meromorphicGerm pole.onRegular pole.onRegular_injective u⁻¹=uniformizer K := by
    rcases reg with ⟨dn,_⟩ | ⟨_,coord⟩
    · have dn' : D.eval a≠0 := dn
      simp [fibreValue,dn'] at inf
    · exact coord
  obtain ⟨P,R,res,eqn⟩ := infinity_polynomial_translation (pole.twistForm h+infinityExpansion F/uniformizer K^2)
  refine ⟨F+algebraMap _ (RatFunc K) P,-res,sheet,pole,?_,cr,coord,?_⟩
  · intro b
    refine ⟨(ordinary b).1,(ordinary b).2.1,?_⟩
    rw [map_add,sub_add_eq_sub_sub,finiteExpansion_poly]
    exact (series K).range.sub_mem (ordinary b).2.2 ⟨_,rfl⟩
  · refine ⟨R,?_⟩
    rw [map_add,infinityExpansion_polynomial,add_div,map_neg,← add_assoc,eqn]
    ring

#print axioms invertTarget_X
#print axioms invertTarget_C
#print axioms infinityExpansion_polynomial
#print axioms physical_projective_translation
end
end CubicDescentAssembly
