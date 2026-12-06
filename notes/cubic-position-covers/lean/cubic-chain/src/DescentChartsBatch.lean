-- Generated from the physical sheet and rational translation sources by pack_cyclic.py charts.
import CubicInteriorCost
import CubicDistinctFibres
import CubicRegularMomentumGauge
import Mathlib.Algebra.Polynomial.Taylor

-- DescentSimpleSheet.lean SHA256 7ee45422d34929324883a6cc906e0706c6ef3e3431ec3e27e43c242c10cfc55c

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Finite rational principal part. Index n records the pole of order n+1. -/
def principalTerms {L : Type*} [Field L] (coeffMap : K →+* L) (z : L)
    (terms : List (ℕ × K)) : L :=
  (terms.map fun t => coeffMap t.2 / z^(t.1+1)).sum

abbrev germConst (K : Type*) [Field K] := (series K).comp (C (R := K))

/-- Every meromorphic local form admits a finite principal part in the target
uniformizer. The witness has scalar coefficients and no formal denominators. -/
theorem finite_principal_terms (H : Meromorphic K) :
    ∃ (terms : List (ℕ × K)) (R : PowerSeries K),
      H=series K R + principalTerms (germConst K) (uniformizer K) terms := by
  obtain ⟨l,f,rfl⟩ := finite_pole H
  induction l generalizing f with
  | zero => exact ⟨[],f,by simp [principalTerms]⟩
  | succ n ih =>
    let tail := PowerSeries.mk (fun i => coeff (i+1) f)
    obtain ⟨ts,R,part⟩ := ih tail
    refine ⟨(n,constantCoeff f)::ts,R,?_⟩
    have eqn := congrArg (series K) (eq_shift_mul_X_add_const f)
    change series K f=series K (tail*X+C (constantCoeff f)) at eqn
    rw [map_add,map_mul] at eqn
    have nz : uniformizer K ≠ 0 := (map_ne_zero_iff _
      (IsFractionRing.injective (PowerSeries K) (Meromorphic K))).mpr X_ne_zero
    have split : series K f/uniformizer K^(n+1) = series K tail/uniformizer K^n +
        germConst K (constantCoeff f)/uniformizer K^(n+1) := by
      rw [eqn,pow_succ]
      change (series K tail*uniformizer K+germConst K (constantCoeff f)) / _ = _
      field_simp [nz]
    rw [split,part]
    simp [principalTerms,add_assoc,add_comm,add_left_comm]

/-- An actual simple interior source point supplies a normalized target chart.
The second branch uses the reciprocal of the original target position. -/
theorem simple_physical_coordinate [IsAlgClosed K] {r a : K} (hr : Transcendental ℚ r)
    (ha : a≠0) (u : positionField) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree → fibreIndex N D a=1 →
    ∃ c : SourceGerm K, c.r=r ∧ c.a=a ∧
      ((D.eval a≠0 ∧ meromorphicGerm c.onRegular c.onRegular_injective u=
          series K (C (N.eval a/D.eval a)+X)) ∨
       (D.eval a=0 ∧ meromorphicGerm c.onRegular c.onRegular_injective u⁻¹=uniformizer K)) := by
  intro v N D deg index
  obtain ⟨s,k,sr,sa,nk,chart⟩ := position_chart_at_point hr ha u deg
  obtain ⟨c,φ,cr,ca,ev,constant,power⟩ := s.absorb_point_scale 1 (by decide) k nk
  refine ⟨c,cr.trans sr,ca.trans sa,?_⟩
  rcases chart with ⟨finite,H⟩ | ⟨pole,H⟩
  · change D.eval a≠0 at finite
    have ix : (N-Polynomial.C (N.eval a/D.eval a)*D).rootMultiplicity a=1 := by
      simpa only [fibreIndex,if_neg finite] using index
    rw [ix] at H
    left
    refine ⟨finite,?_⟩
    rw [ev,H,(series K).map_add,φ.map_add,constant,power,(series K).map_add]
    simp [N,D,v]
  · change D.eval a=0 at pole
    have ix : D.rootMultiplicity a=1 := by simpa only [fibreIndex,if_pos pole] using index
    rw [ix] at H
    right
    refine ⟨pole,?_⟩
    rw [map_inv₀,ev,← map_inv₀,H,power,pow_one]

/-- In an actual target-coordinate germ, *every rational source twist*, even
one with an irregular pole, is a finite rational target principal part plus
a regular gauge. The same correction works for the momentum of every row. -/
theorem simple_physical_momentum (c : SourceGerm K) (u h : positionField)
    (hn : positionDerivative u≠0) (b : K)
    (coord : meromorphicGerm c.onRegular c.onRegular_injective u=series K (C b+X)) :
    ∃ (ts : List (ℕ × K)) (R : PowerSeries K),
      c.twistForm h=series K R+principalTerms (germConst K) (uniformizer K) ts ∧
      ∀ m : ℕ, ∃ g : PowerSeries K, constantCoeff g=1 ∧
        seriesEmbedding m g*c.onOperators m (genericMomentum u h)=
          (localDerivative K m+meromorphicLocal m (principalTerms (germConst K) (uniformizer K) ts))*seriesEmbedding m g := by
  obtain ⟨ts,R,part⟩ := finite_principal_terms (c.twistForm h)
  refine ⟨ts,R,part,?_⟩
  intro m
  have jac : (derivative c.S).subst c.T * derivative c.T = 1 := by
    rw [← derivative_subst c.ht,c.st,derivative_X]
  have recover : c.jacobian m * meromorphicLocal m (c.twistForm h) = c.onPositions m h := by
    rw [twistForm,map_mul,meromorphic_series,meromorphicGerm_at,jacobian,← mul_assoc,← map_mul,jac,map_one,one_mul]
    rfl
  have du := c.translated_jacobian m 1 u b (by simpa only [pow_one] using coord)
  obtain ⟨g,unit,action⟩ := c.regular_gauge_of_jacobian m 1 (by decide) u h hn du R
    (principalTerms (germConst K) (uniformizer K) ts) (by
      rw [← recover,part,map_add,meromorphic_series]; simp)
  have plain := target_scaled_relation (K := K) m 1 (by decide) (0 : PowerSeries K)
  simp at plain
  exact ⟨g,unit,by simpa only [plain] using action⟩

#print axioms finite_principal_terms
#print axioms simple_physical_coordinate
#print axioms simple_physical_momentum
end
end CubicDescentAssembly

-- DescentPrincipalGlue.lean SHA256 b57c73e195fa42adc407bf9a1cd9363b490bd639e5a1ea5fa6b8b2cae2b082fb

namespace CubicDescentAssembly
open CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def polynomialAt (a : K) : Polynomial K →+* PowerSeries K :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.taylorEquiv a).toRingHom

def finiteExpansion (a : K) : RatFunc K →+* Meromorphic K :=
  IsFractionRing.lift (g := (series K).comp (polynomialAt a))
    ((IsFractionRing.injective (PowerSeries K) (Meromorphic K)).comp
      ((Polynomial.coe_injective K).comp (Polynomial.taylorEquiv a).injective))

theorem finiteExpansion_poly (a : K) (p : Polynomial K) :
    finiteExpansion a (algebraMap _ (RatFunc K) p)=series K (polynomialAt a p) :=
  IsFractionRing.lift_algebraMap _ p

private theorem at_constant (a b : K) : finiteExpansion a (RatFunc.C b)=germConst K b := by
  rw [← RatFunc.algebraMap_C,finiteExpansion_poly]
  change series K ((Polynomial.taylor a (Polynomial.C b) : Polynomial K) : PowerSeries K)=_
  rw [Polynomial.taylor_C,Polynomial.coe_C]; rfl

private theorem at_variable (a : K) : finiteExpansion a RatFunc.X=uniformizer K + germConst K a := by
  rw [← RatFunc.algebraMap_X,finiteExpansion_poly]
  change series K ((Polynomial.taylor a Polynomial.X : Polynomial K) : PowerSeries K)=_
  rw [Polynomial.taylor_X,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,map_add]; rfl

private theorem map_terms {F L : Type*} [Field F] [Field L] (φ : F →+* L)
    (c : K →+* F) (z : F) (ts : List (ℕ × K)) :
    φ (principalTerms c z ts) = principalTerms (φ.comp c) (φ z) ts := by
  induction ts with
  | nil => simp [principalTerms]
  | cons x xs ih => simpa [principalTerms,map_div₀,map_pow] using congrArg (fun v => φ (c x.2)/(φ z)^(x.1+1)+v) ih

private theorem terms_regular (v : PowerSeries K) (unit : PowerSeries.constantCoeff v≠0)
    (ts : List (ℕ × K)) : principalTerms (germConst K) (series K v) ts ∈ (series K).range := by
  have inv : series K v⁻¹=(series K v)⁻¹ := by
    have H := congrArg (series K) (PowerSeries.mul_inv_cancel v unit)
    rw [map_mul,map_one] at H
    have nz : series K v≠0 := left_ne_zero_of_mul (H ▸ one_ne_zero)
    apply mul_left_cancel₀ nz
    rw [H,mul_inv_cancel₀ nz]
  induction ts with
  | nil => exact (series K).range.zero_mem
  | cons t ts ih =>
    apply (series K).range.add_mem _ ih
    refine ⟨PowerSeries.C t.2*(v⁻¹)^(t.1+1),?_⟩
    simp only [map_mul,map_pow,inv,div_eq_mul_inv,inv_pow]; rfl

private theorem at_principal (a b : K) (ts : List (ℕ × K)) :
    finiteExpansion a (principalTerms RatFunc.C (RatFunc.X-RatFunc.C b) ts)=
      principalTerms (germConst K) (uniformizer K+germConst K (a-b)) ts := by
  rw [map_terms,map_sub,at_variable,at_constant,map_sub,add_sub_assoc]
  congr 1
  exact RingHom.ext (at_constant a)

/-- Weak approximation for one-forms in the fixed affine target coordinate.
One rational correction realizes all chosen local polar parts, at once. -/
theorem common_finite_translation (H : K → Meromorphic K) (bad : Finset K)
    (outside : ∀ b ∉ bad, H b ∈ (series K).range) :
    ∃ F : RatFunc K, ∀ b : K, H b - finiteExpansion b F ∈ (series K).range := by
  classical
  choose ts R parts using fun b => finite_principal_terms (H b)
  let localPart (a : K) := principalTerms RatFunc.C (RatFunc.X-RatFunc.C a) (ts a)
  have off (a b : K) (ne : b≠a) : finiteExpansion b (localPart a) ∈ (series K).range := by
    dsimp only [localPart]
    rw [at_principal]
    let v : PowerSeries K := PowerSeries.X+PowerSeries.C (b-a)
    have unit : PowerSeries.constantCoeff v≠0 := by simpa [v] using sub_ne_zero.mpr ne
    simpa [v,germConst,uniformizer] using terms_regular v unit (ts a)
  refine ⟨∑ a ∈ bad, localPart a,?_⟩
  intro b
  rw [map_sum]
  by_cases hb : b ∈ bad
  · rw [← Finset.sum_erase_add _ _ hb,sub_add_eq_sub_sub_swap]
    apply (series K).range.sub_mem _ ((series K).range.sum_mem (fun a ha => off a b (Finset.ne_of_mem_erase ha).symm))
    have own : finiteExpansion b (localPart b) = principalTerms (germConst K) (uniformizer K) (ts b) := by
      simp [localPart,at_principal]
    exact ⟨R b,by rw [own,parts b,add_sub_cancel_right]⟩
  · exact (series K).range.sub_mem (outside b hb) ((series K).range.sum_mem
      (fun a ha => off a b (fun eqn => hb (eqn ▸ ha))))

/-- The polynomial freedom in the finite chart removes all poles of order at
least two at infinity. Its Jacobian is dz/ds=−1/s² for s=1/z. -/
theorem infinity_polynomial_translation (H : Meromorphic K) :
    ∃ (P : Polynomial K) (R : PowerSeries K) (res : K), H=series K R +
      germConst K res/uniformizer K - P.eval₂ (germConst K) (uniformizer K)⁻¹/uniformizer K^2 := by
  obtain ⟨ts,R,parts⟩ := finite_principal_terms H
  have decompose (xs : List (ℕ × K)) : ∃ (P : Polynomial K) (res : K),
      principalTerms (germConst K) (uniformizer K) xs = germConst K res/uniformizer K -
        P.eval₂ (germConst K) (uniformizer K)⁻¹/uniformizer K^2 := by
    induction xs with
    | nil => exact ⟨0,0,by simp [principalTerms]⟩
    | cons t ts ih =>
      obtain ⟨P,l,ih⟩ := ih
      obtain ⟨n,c⟩ := t
      cases n with
      | zero =>
        refine ⟨P,c+l,?_⟩
        change germConst K c / uniformizer K^1 + principalTerms _ _ ts = _
        rw [ih,map_add,add_div,pow_one]; ring
      | succ n =>
        refine ⟨P-Polynomial.C c*Polynomial.X^n,l,?_⟩
        change germConst K c / uniformizer K^(n+1+1) + principalTerms _ _ ts = _
        rw [ih,Polynomial.eval₂_sub,Polynomial.eval₂_mul,Polynomial.eval₂_C,
          Polynomial.eval₂_pow,Polynomial.eval₂_X,pow_succ,pow_succ]
        have nz : uniformizer K≠0 := (map_ne_zero_iff _
          (IsFractionRing.injective (PowerSeries K) (Meromorphic K))).mpr PowerSeries.X_ne_zero
        have cancel : uniformizer K^n * (uniformizer K)⁻¹^n=1 := by
          rw [← mul_pow,mul_inv_cancel₀ nz,one_pow]
        field_simp [nz,inv_pow] <;> linear_combination -(germConst K c)*cancel
  obtain ⟨P,l,eqn⟩ := decompose ts
  exact ⟨P,R,l,by rw [parts,eqn]; ring⟩

/-- A rational coefficient whose expansion is regular at every finite target
value is represented by a polynomial in the original affine target coordinate. -/
theorem polynomial_of_finite_regular [IsAlgClosed K] (F : RatFunc K)
    (reg : ∀ b : K, finiteExpansion b F ∈ (series K).range) :
    ∃ p : Polynomial K, algebraMap _ (RatFunc K) p=F := by
  have residue (b : K) (p : Polynomial K) : PowerSeries.constantCoeff (polynomialAt b p)=p.eval b :=
    germ_residue b p
  have noRoot (b : K) : F.denom.eval b≠0 := by
    obtain ⟨S,hs⟩ := reg b
    have denom : algebraMap (Polynomial K) (RatFunc K) F.denom≠0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr F.denom_ne_zero
    have prod := congrArg (finiteExpansion b) ((div_eq_iff denom).mp (RatFunc.num_div_denom F))
    rw [map_mul,finiteExpansion_poly,finiteExpansion_poly,← hs,← map_mul] at prod
    have pol := (IsFractionRing.injective (PowerSeries K) (Meromorphic K)) prod
    have values := congrArg (PowerSeries.constantCoeff (R := K)) pol
    rw [map_mul,residue,residue] at values
    intro root
    obtain ⟨A,B,bez⟩ := F.isCoprime_num_denom
    have one := congrArg (Polynomial.eval b) bez
    simp [values,root] at one
  have degree := CubicDescentBounds.denominator_degree_zero noRoot
  have denom := Polynomial.eq_C_of_natDegree_eq_zero degree
  have lc : F.denom.coeff 0=1 := by
    have top : F.denom.leadingCoeff=1 := F.monic_denom
    simpa [Polynomial.leadingCoeff,degree] using top
  refine ⟨F.num,?_⟩
  rw [lc,Polynomial.C_1] at denom
  simpa only [denom,map_one,div_one] using RatFunc.num_div_denom F

#print axioms finiteExpansion_poly
#print axioms common_finite_translation
#print axioms infinity_polynomial_translation
#print axioms polynomial_of_finite_regular
end
end CubicDescentAssembly

-- DescentPhysicalTranslations.lean SHA256 161d94b0b4622ca0012b662a9bc390c768be434b0d8e217f6a0b6119fa317bae

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- A physical source twist can need a correction only above a zero of the
reduced denominator of its actual rational coefficient. Uniformizer changes
with inverse substitution preserve this statement. -/
theorem physical_twist_regular (c : SourceGerm K) (h : positionField)
    (good : ((positionLineEquiv h).denom.map (baseValue c.r c.generic)).eval c.a≠0) :
    c.twistForm h ∈ (series K).range := by
  let s := (substAlgHom (R := K) c.ht).toRingHom.copy (fun f => f.subst c.T) (coe_substAlgHom c.ht).symm
  let f := (positionLineEquiv h).num.map (baseValue c.r c.generic)
  let d := (positionLineEquiv h).denom.map (baseValue c.r c.generic)
  let v := germ c.a d
  have unit : constantCoeff v≠0 := by rw [show constantCoeff v=d.eval c.a from germ_residue _ _]; exact good
  let φ := (series K).comp s
  have H := congrArg φ (PowerSeries.mul_inv_cancel v unit)
  rw [map_mul,map_one] at H
  have nz : φ v ≠ 0 := left_ne_zero_of_mul (H ▸ one_ne_zero)
  have inv : (φ v)⁻¹ = φ v⁻¹ := by apply mul_left_cancel₀ nz; rw [mul_inv_cancel₀ nz,H]
  refine ⟨derivative c.T*s (germ c.a f*v⁻¹),?_⟩
  rw [twistForm,map_mul,c.rational_position_germ h]
  congr 1
  change φ (germ c.a f*v⁻¹) = φ (germ c.a f)/φ v
  rw [map_mul,div_eq_mul_inv,inv]

/-- Starting from the original rational position and the geometric simple
sheet hypothesis, a *single rational target translation* clears the physical
scalar form at all finite target points on suitable genuinely physical sheets. -/
theorem simple_sheets_common_translation [IsAlgClosed K] {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ b : K, ∃ a : K, a≠0 ∧ fibreValue N D a=some b ∧ fibreIndex N D a=1) →
    ∃ (F : RatFunc K) (sheet : K → SourceGerm K), ∀ b : K,
      (sheet b).r=r ∧ meromorphicGerm (sheet b).onRegular (sheet b).onRegular_injective u=series K (C b+X) ∧
      (sheet b).twistForm h - finiteExpansion b F ∈ (series K).range := by
  classical
  intro v N D deg simple
  choose a an target index using simple
  have form (b : K) : ∃ c : SourceGerm K, c.r=r ∧ c.a=a b ∧
      meromorphicGerm c.onRegular c.onRegular_injective u=series K (C b+X) := by
    obtain ⟨c,cr,ca,hfin | hpole⟩ := simple_physical_coordinate hr (an b) u deg (index b)
    · have dn : D.eval (a b)≠0 := hfin.1
      have value : N.eval (a b)/D.eval (a b)=b := by simpa [fibreValue,dn] using target b
      exact ⟨c,cr,ca,value ▸ hfin.2⟩
    · have dz : D.eval (a b)=0 := hpole.1
      have bad := target b
      simp [fibreValue,dz] at bad
  choose c cr ca chart using form
  let den := (positionLineEquiv h).denom.map (baseValue r hr)
  have den_ne : den≠0 := (Polynomial.map_ne_zero_iff (baseValue r hr).injective).mpr (positionLineEquiv h).denom_ne_zero
  let bad := den.roots.toFinset.image (fun t => N.eval t/D.eval t)
  have outside (b : K) (away : b ∉ bad) : (c b).twistForm h ∈ (series K).range := by
    apply physical_twist_regular
    have base_eq {s t : K} (hs : Transcendental ℚ s) (ht : Transcendental ℚ t) (e : s=t) :
        baseValue s hs=baseValue t ht := by subst t; rfl
    rw [base_eq (c b).generic hr (cr b),ca]
    change den.eval (a b)≠0
    intro root
    have val := target b
    unfold fibreValue at val
    split at val
    · contradiction
    · apply away
      exact Finset.mem_image.mpr ⟨a b,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots den_ne).mpr root),Option.some.inj val⟩
  obtain ⟨F,regular⟩ := common_finite_translation (fun b => (c b).twistForm h) bad outside
  exact ⟨F,c,fun b => ⟨cr b,chart b,regular b⟩⟩

#print axioms physical_twist_regular
#print axioms simple_sheets_common_translation
end
end CubicDescentAssembly
