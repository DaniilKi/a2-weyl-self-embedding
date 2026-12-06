-- A finite Laurent gauge gives polynomial source rows at the actual ramified point.
import DescentMarkedPrimeInput

-- DescentFiniteSourceGauge.lean SHA256 a50d21fb7fd21aa6dc704521eb3d62890a249c20abb837c7746a0f1fc497baeb

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre AlgebraicAnalysis OreDivision OreAssociativity
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

/-- In the normalized physical double coordinate, conjugation removes the
entire regular part of the scalar one-form, including for an irregular twist.
The residual scalar is a finite Laurent principal part divided by 2s. -/
theorem finite_source_gauge (c : SourceGerm K) (u h : positionField) (w : K) (F : RatFunc K)
    (hn : positionDerivative u≠0)
    (coord : meromorphicGerm c.onRegular c.onRegular_injective u=series K (PowerSeries.C w+PowerSeries.X^2)) :
    ∃ (ts : List (ℕ × K)) (φ : LocalDivision K 0 →+* LocalDivision K 0),
      (∀ f : Meromorphic K, φ (meromorphicLocal 0 f)=meromorphicLocal 0 f) ∧
      (∀ L ∈ (regularRealization (K:=K) 0).range, φ L∈(regularRealization (K:=K) 0).range) ∧
      φ (ramifiedOrdinary c u h w 2 (by decide) 0 F)=targetDerivative 0 2 (0 : PowerSeries K)+
        meromorphicLocal 0 (principalTerms (germConst K) (uniformizer K) ts/(2*uniformizer K)) := by
  let J := 2*uniformizer K
  let η := ramifiedExpansion w 2 (by decide) F
  let : CharZero (Meromorphic K) := charZero_of_injective_ringHom (f:=germConst K)
    ((IsFractionRing.injective (PowerSeries K) (Meromorphic K)).comp PowerSeries.C_injective :
      Function.Injective (germConst K))
  have jn : J≠0 := mul_ne_zero (by norm_num) ((map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) (Meromorphic K))).mpr PowerSeries.X_ne_zero)
  obtain ⟨ts,R,part⟩ := finite_principal_terms (c.twistForm h-J*η)
  let L := principalTerms (germConst K) (uniformizer K) ts/J
  have form : c.twistForm h=series K R+J*(η+L) := by
    dsimp only [L]
    rw [mul_add,mul_div_cancel₀ _ jn]
    linear_combination part
  have jac : (PowerSeries.derivative c.S).subst c.T * PowerSeries.derivative c.T=1 := by
    rw [←PowerSeries.derivative_subst c.ht,c.st,PowerSeries.derivative_X]
  have recover : c.jacobian 0*meromorphicLocal 0 (c.twistForm h)=c.onPositions 0 h := by
    rw [twistForm,map_mul,meromorphic_series,meromorphicGerm_at,jacobian,←mul_assoc,←map_mul,jac,map_one,one_mul]
    rfl
  have jmap : meromorphicLocal 0 J=2*localCoordinate K 0 := by
    dsimp only [J]
    rw [map_mul,map_ofNat,show uniformizer K=series K PowerSeries.X from rfl,meromorphic_series]; rfl
  obtain ⟨g,gu,act⟩ := c.regular_gauge_of_jacobian 0 2 (by decide) u h hn (c.translated_jacobian 0 2 u w coord)
    R (η+L) (by rw [←recover,form,map_add,map_mul,meromorphic_series,jmap]; simp)
  let G := seriesEmbedding 0 g
  have nz : G≠0 := (map_ne_zero_iff _ (seriesEmbedding_injective 0)).mpr (fun z => by simp [z] at gu)
  let φ : LocalDivision K 0 →+* LocalDivision K 0 := {
    toFun := fun a => G*a*G⁻¹
    map_one' := by simp [nz]
    map_mul' := by intro a b; simp only [mul_assoc,inv_mul_cancel_left₀ nz]
    map_zero' := by simp
    map_add' := by intro a b; simp [mul_add,add_mul] }
  have fixed (t : Meromorphic K) : φ (meromorphicLocal 0 t)=meromorphicLocal 0 t := by
    have comm := ((Commute.all (series K g) t).map (meromorphicLocal 0)).eq
    rw [meromorphic_series] at comm
    change seriesEmbedding 0 g*meromorphicLocal 0 t*G⁻¹=_
    rw [comm,mul_inv_cancel_right₀ nz]
  have momentum : φ (c.onOperators 0 (genericMomentum u h))=targetDerivative 0 2 (0 : PowerSeries K)+meromorphicLocal 0 (η+L) := by
    change seriesEmbedding 0 g*_*G⁻¹=_
    rw [act,mul_inv_cancel_right₀ nz]
  refine ⟨ts,φ,fixed,fun T ht => regular_gauge_member 0 g gu T ht,?_⟩
  change φ (c.onOperators 0 (genericMomentum u h)-meromorphicLocal 0 η)=_+meromorphicLocal 0 L
  rw [map_sub,momentum,fixed,map_add]
  abel

/-- Both original rows are regular for the same finite Laurent scalar,
with zero and the normalized double in the same parameter. -/
theorem marked_rows_finite_gauge {ι : BaseLine →+* K} {r : K} {u h : positionField} {P Q : longitudinal}
    (M : MarkedPhysicalAffinePair ι r u h P Q) (unit : Q*P-P*Q=1) :
    ∃ ts : List (ℕ × K),
    let J := 2*uniformizer K
    let ordinary := targetDerivative 0 2 (0 : PowerSeries K)+
      meromorphicLocal 0 (principalTerms (germConst K) (uniformizer K) ts/J)
    let cf := (ramifiedScalar M.w 2 (by decide) 0).comp targetPolynomial
    M.p.eval₂ cf ordinary∈(regularRealization (K:=K) 0).range ∧
    M.q.eval₂ cf ordinary∈(regularRealization (K:=K) 0).range := by
  let z := missingTargetChart u M.b
  obtain ⟨ts,φ,fixed,pres,action⟩ := finite_source_gauge M.c z h M.w M.F
    (regenerative_derivative_ne z h P Q unit M.field_eq) M.coordinate
  refine ⟨ts,?_⟩
  intro J ordinary cf
  have regular {T : longitudinal} (op : Polynomial (Polynomial K))
      (pull : M.c.onOperators 0 (chartSource T)=ramifiedRowAt M.c z h M.w 2 (by decide) M.F op)
      (reg : ∃ f j, M.c.onOperators 0 (chartSource T)=localOperator 0 f j) :
      op.eval₂ cf ordinary∈(regularRealization (K:=K) 0).range := by
    obtain ⟨f,j,hf⟩ := reg
    have mem : M.c.onOperators 0 (chartSource T)∈(regularRealization (K:=K) 0).range := by
      rw [hf,localOperator]
      apply Subring.sum_mem
      intro i _
      let S := (regularRealization (K:=K) 0).range
      have form : seriesEmbedding 0 (f i)∈S := ⟨normalCoefficient _ _,regularRealization_coeff 0 _⟩
      have dx : localDerivative K 0∈S := ⟨normalVariable _,regularRealization_variable 0⟩
      exact S.mul_mem form (S.pow_mem dx _)
    have moved := pres _ mem
    rw [pull,ramifiedRowAt,Polynomial.eval₂_eq_sum_range,map_sum] at moved
    rw [Polynomial.eval₂_eq_sum_range]
    convert moved using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,map_pow,action]
    exact congrArg (fun t => t*ordinary^i) (fixed _).symm
  exact ⟨regular M.p M.sourceP M.regularP,regular M.q M.sourceQ M.regularQ⟩

#print axioms finite_source_gauge
#print axioms marked_rows_finite_gauge
end
end CubicDescentAssembly

-- DescentRationalDoubleRows.lean SHA256 81cf564b7a4f696e8785e053498d1558a49492be8cf4d4351609fe6c8b154864

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre AlgebraicAnalysis OreDivision OreAssociativity Polynomial
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

namespace PhysicalDouble

def rationalOre (K : Type*) [Field K] [CharZero K] : OreDivisionDerivation (RatFunc K) where
  toFun := rationalDerivation
  map_zero' := map_zero _
  map_add' := map_add _
  leibniz' a b := by change rationalDerivation (a*b)=_; rw [Derivation.leibniz]; simp [smul_eq_mul]; ring

def position (w : K) : Polynomial K →+* RatFunc K :=
  eval₂RingHom RatFunc.C (RatFunc.C w+RatFunc.X^2)

omit [CharZero K] in
private theorem position_C (w a : K) : position w (C a)=RatFunc.C a := eval₂_C ..

omit [CharZero K] in
private theorem position_X (w : K) : position w X=RatFunc.C w+RatFunc.X^2 := eval₂_X ..

def scale (K : Type*) [Field K] : RatFunc K := (2*RatFunc.X)⁻¹

def polar (ts : List (ℕ × K)) : RatFunc K := principalTerms RatFunc.C RatFunc.X ts

/-- The finite rational operator obtained by substituting the physical
position and momentum into a polynomial target row, in normal order. -/
def pullback (w : K) (ts : List (ℕ × K)) (p : Polynomial (Polynomial K)) : NormalOre (rationalOre K) :=
  let δ := rationalOre K
  p.eval₂ ((normalCoefficient δ).comp (position w))
    (normalCoefficient δ (scale K)*normalVariable δ+normalCoefficient δ (scale K*polar ts))

private def ordinary (b : K) : OreAmbient (RatFunc K) (LocalDivision K 0) (rationalOre K) where
  embed := finiteScalar b 0
  x := localDerivative K 0
  relation t := (sub_eq_iff_eq_add.mp (finite_scalar_derivative t b 0)).trans (add_comm _ _)

private theorem pullback_eval (w b : K) (ts : List (ℕ × K)) (p : Polynomial (Polynomial K)) :
    oreLift _ (ordinary b) (pullback w ts p) =
      p.eval₂ ((finiteScalar b 0).comp (position w))
        (finiteScalar b 0 (scale K)*localDerivative K 0+finiteScalar b 0 (scale K*polar ts)) := by
  rw [pullback,eval₂_eq_sum_range,map_sum,eval₂_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_mul,map_pow,map_add,RingHom.comp_apply,oreLift_coefficient,oreLift_variable]
  rfl

private theorem scalarC (b t : K) : finiteScalar b 0 (RatFunc.C t)=seriesEmbedding 0 (PowerSeries.C t) := by
  change meromorphicLocal 0 (finiteExpansion b _)=_
  rw [←ramifiedExpansion_one,ramifiedExpansion_C]; exact meromorphic_series .. 

private theorem scalarX (b : K) : finiteScalar b 0 RatFunc.X=seriesEmbedding 0 (PowerSeries.C b+PowerSeries.X) := by
  change meromorphicLocal 0 (finiteExpansion b _)=_
  rw [←ramifiedExpansion_one,ramifiedExpansion_X,pow_one,meromorphic_series]

private theorem position_zero (w : K) :
    (finiteScalar 0 0).comp (position w)=(ramifiedScalar w 2 (by decide) 0).comp targetPolynomial := by
  apply Polynomial.ringHom_ext
  · intro a
    change finiteScalar 0 0 ((position w) (C a))=ramifiedScalar w 2 _ 0 (algebraMap _ _ (C a))
    rw [position_C,RatFunc.algebraMap_C,scalarC,ramified_constant]
  · change finiteScalar 0 0 ((position w) X)=ramifiedScalar w 2 _ 0 (algebraMap _ _ X)
    rw [position_X,RatFunc.algebraMap_X,map_add,map_pow,scalarC,scalarX]
    change _=meromorphicLocal 0 (ramifiedExpansion w 2 _ RatFunc.X)
    rw [ramifiedExpansion_X,meromorphic_series]
    simp only [map_add,map_pow,map_zero,zero_add]

set_option maxHeartbeats 450000 in
private theorem momentum_zero (ts : List (ℕ × K)) :
    finiteScalar 0 0 (scale K)*localDerivative K 0+finiteScalar 0 0 (scale K*polar ts)=
      targetDerivative 0 2 (0 : PowerSeries K)+meromorphicLocal 0
        (principalTerms (germConst K) (uniformizer K) ts/(2*uniformizer K)) := by
  let : CharZero (LocalDivision K 0) := charZero_of_injective_ringHom (f:=affineConstants K)
    ((seriesEmbedding_injective 0).comp PowerSeries.C_injective : Function.Injective (affineConstants K))
  have J : (2*localCoordinate K 0)≠0 := mul_ne_zero (by norm_num) (localCoordinate_ne_zero 0)
  have scaleEq : finiteScalar 0 0 (scale K)=(2*localCoordinate K 0)⁻¹ := by
    rw [scale,map_inv₀,map_mul,map_ofNat,scalarX]; simp [localCoordinate]
  have der := target_scaled_relation (K:=K) 0 2 (by decide) (0 : PowerSeries K)
  simp only [Nat.reduceSub,pow_one,map_zero,mul_zero,sub_zero,Nat.cast_ofNat] at der
  have dEq : (2*localCoordinate K 0)⁻¹*localDerivative K 0=targetDerivative 0 2 (0 : PowerSeries K) := by
    rw [←der,inv_mul_cancel_left₀ J]
  have principal (l : List (ℕ × K)) :
      finiteExpansion 0 (polar l)=principalTerms (germConst K) (uniformizer K) l := by
    have x : finiteExpansion (0:K) RatFunc.X=uniformizer K := by
      rw [←ramifiedExpansion_one,ramifiedExpansion_X]; simp [uniformizer]
    induction l with
    | nil => simp [polar,principalTerms]
    | cons t l ih =>
      change finiteExpansion 0 (RatFunc.C t.2/RatFunc.X^(t.1+1)+polar l)=
        germConst K t.2/uniformizer K^(t.1+1)+principalTerms (germConst K) (uniformizer K) l
      rw [map_add,map_div₀,map_pow,x,ih,←ramifiedExpansion_one,ramifiedExpansion_C]
  have sEq : finiteExpansion (0:K) (scale K)=(2*uniformizer K)⁻¹ := by
    rw [scale,map_inv₀,map_mul,map_ofNat,←ramifiedExpansion_one,ramifiedExpansion_X]; simp [uniformizer]
  rw [scaleEq,dEq]
  apply congrArg (fun t => targetDerivative 0 2 (0 : PowerSeries K)+meromorphicLocal 0 t)
  change finiteExpansion 0 (scale K*polar ts)=_
  rw [map_mul,sEq,principal,div_eq_mul_inv,mul_comm ((2*uniformizer K)⁻¹)]

private theorem regular_off_zero (w b : K) (bn : b≠0) (ts : List (ℕ × K)) (p : Polynomial (Polynomial K)) :
    oreLift _ (ordinary b) (pullback w ts p)∈(regularRealization (K:=K) 0).range := by
  let S := (regularRealization (K:=K) 0).range
  have cf (f : PowerSeries K) : seriesEmbedding 0 f∈S := ⟨normalCoefficient _ _,regularRealization_coeff 0 _⟩
  have inv (f : PowerSeries K) (live : PowerSeries.constantCoeff f≠0) : (seriesEmbedding 0 f)⁻¹∈S := by
    have id := congrArg (seriesEmbedding 0) (PowerSeries.mul_inv_cancel f live)
    rw [map_mul,map_one] at id
    have nz := left_ne_zero_of_mul (id ▸ one_ne_zero)
    have eqn : (seriesEmbedding 0 f)⁻¹=seriesEmbedding 0 f⁻¹ := by apply mul_left_cancel₀ nz; rw [mul_inv_cancel₀ nz,id]
    exact eqn ▸ cf _
  have const (a : K) : finiteScalar b 0 (RatFunc.C a)∈S := scalarC b a ▸ cf _
  have x : finiteScalar b 0 RatFunc.X∈S := scalarX b ▸ cf _
  have xi : (finiteScalar b 0 RatFunc.X)⁻¹∈S := by rw [scalarX]; exact inv _ (by simpa using bn)
  have scaleReg : finiteScalar b 0 (scale K)∈S := by
    rw [scale,map_inv₀,map_mul,map_ofNat,scalarX,←show seriesEmbedding 0 (2*(PowerSeries.C b+PowerSeries.X))=
      2*seriesEmbedding 0 (PowerSeries.C b+PowerSeries.X) from by rw [map_mul,map_ofNat]]
    exact inv _ (by
      rw [show (2 : PowerSeries K)=PowerSeries.C (2:K) from (map_ofNat _ _).symm]
      simpa using mul_ne_zero (by norm_num : (2:K)≠0) bn)
  have poles (l : List (ℕ × K)) : finiteScalar b 0 (polar l)∈S := by
    induction l with
    | nil => simp [polar,principalTerms]
    | cons t l ih =>
      change finiteScalar b 0 (RatFunc.C t.2/RatFunc.X^(t.1+1)+polar l)∈S
      rw [map_add,map_div₀,map_pow,div_eq_mul_inv,←inv_pow]
      exact S.add_mem (S.mul_mem (const _) (S.pow_mem xi _)) ih
  have pos (q : Polynomial K) : finiteScalar b 0 (position w q)∈S := by
    induction q using Polynomial.induction_on' with
    | add q t h j => rw [map_add,map_add]; exact S.add_mem h j
    | monomial n a =>
      rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,position_C,position_X,
        map_mul,map_pow,map_add,map_pow]
      exact S.mul_mem (const _) (S.pow_mem (S.add_mem (const _) (S.pow_mem x _)) _)
  have der : localDerivative K 0∈S := ⟨normalVariable _,regularRealization_variable 0⟩
  rw [pullback_eval,eval₂_eq_sum_range]
  apply S.sum_mem
  intro i _
  rw [map_mul]
  exact S.mul_mem (pos _) (S.pow_mem (S.add_mem (S.mul_mem scaleReg der) (S.mul_mem scaleReg (poles _))) _)

/-- A target row regular at the physical double has a finite polynomial
source normal form under the exact rational differential substitution. -/
theorem polynomial_source_row [IsAlgClosed K] (w : K) (ts : List (ℕ × K)) (p : Polynomial (Polynomial K))
    (regular : p.eval₂ ((ramifiedScalar w 2 (by decide) 0).comp targetPolynomial)
      (targetDerivative 0 2 (0 : PowerSeries K)+meromorphicLocal 0
        (principalTerms (germConst K) (uniformizer K) ts/(2*uniformizer K)))∈(regularRealization (K:=K) 0).range) :
    ∃ q : Polynomial (Polynomial K), normalForm (rationalOre K) (q.map targetPolynomial)=pullback w ts p := by
  obtain ⟨row,nf⟩ := normalForm_surjective _ (pullback w ts p)
  have reg (b : K) : oreLift _ (ordinary b) (pullback w ts p)∈(regularRealization (K:=K) 0).range := by
    by_cases z : b=0
    · subst b; rwa [pullback_eval,position_zero,momentum_zero]
    · exact regular_off_zero w b z ts p
  obtain ⟨q,rep⟩ := polynomial_row_of_finite_regular row (fun b => by
    have e := reg b
    rw [←nf,oreLift_normalForm] at e
    rw [eval₂_map,eval₂_eq_sum]
    exact e)
  exact ⟨q,rep ▸ nf⟩

end PhysicalDouble

theorem marked_pair_polynomial_source_rows [IsAlgClosed K] {ι : BaseLine →+* K} {r : K}
    {u h : positionField} {P Q : longitudinal} (M : MarkedPhysicalAffinePair ι r u h P Q) (unit : Q*P-P*Q=1) :
    ∃ (ts : List (ℕ × K)) (p q : Polynomial (Polynomial K)),
      normalForm (PhysicalDouble.rationalOre K) (p.map targetPolynomial)=PhysicalDouble.pullback M.w ts M.p ∧
      normalForm (PhysicalDouble.rationalOre K) (q.map targetPolynomial)=PhysicalDouble.pullback M.w ts M.q := by
  obtain ⟨ts,one,two⟩ := marked_rows_finite_gauge M unit
  obtain ⟨p,ep⟩ := PhysicalDouble.polynomial_source_row M.w ts M.p one
  obtain ⟨q,eq⟩ := PhysicalDouble.polynomial_source_row M.w ts M.q two
  exact ⟨ts,p,q,ep,eq⟩

#print axioms CubicDescentAssembly.PhysicalDouble.polynomial_source_row
#print axioms marked_pair_polynomial_source_rows
end
end CubicDescentAssembly
