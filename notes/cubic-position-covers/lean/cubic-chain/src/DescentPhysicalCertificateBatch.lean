-- Finite polynomial identities for the original normalized physical pair.
import DescentClearPhysicalRows
import SamePairPrime
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.Polynomial.Eval.Coeff
import DescentFiniteSourceRowsBatch
import RamifiedPrime

-- DescentIntegralRowIdentity.lean SHA256 0bae850e6ea01b54a61d763f852646176af8fc30a0aa81052659d93b3f27a86f

namespace CubicDescentAssembly.PhysicalDouble
open BirationalBridge Polynomial AlgebraicAnalysis.OreAssociativity
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

abbrev scalarPoly (R : Type*) [CommRing R] := normalCoefficient (polyDeriv R)
abbrev sourceX (R : Type*) [CommRing R] : IntegralWeyl R := scalarPoly R X

def numerator (a b : Polynomial R) : IntegralWeyl R :=
  scalarPoly R a*normalVariable (polyDeriv R)+scalarPoly R b

def shiftedPosition (w : R) : Polynomial R →+* Polynomial R := eval₂RingHom C (C w+X^2)

def integralRow (w : R) (h m : ℕ) (a b : Polynomial R) (p : Polynomial (Polynomial R)) : IntegralWeyl R :=
  clearedRow (sourceX R) (numerator a b) (scalarPoly R a) (h+1) m
    (fun j => scalarPoly R (shiftedPosition w (p.coeff j)))

private theorem numerator_relation (a b : Polynomial R) :
    numerator a b*sourceX R=sourceX R*numerator a b+scalarPoly R a := by
  have dx := normalVariable_mul_coefficient (polyDeriv R) (X : Polynomial R)
  change normalVariable (polyDeriv R)*sourceX R=sourceX R*normalVariable (polyDeriv R)+scalarPoly R X.derivative at dx
  rw [derivative_X,map_one] at dx
  have ac := ((Commute.all a X).map (scalarPoly R)).eq
  have bc := ((Commute.all b X).map (scalarPoly R)).eq
  rw [numerator,add_mul,mul_add,mul_assoc,dx,mul_add,mul_one,←mul_assoc,ac,bc]; noncomm_ring

/-- An equality of rational physical rows is exactly one equality in the
ordinary polynomial Weyl algebra after multiplying by a position power. -/
theorem integral_row_iff {E : Type*} [Ring E] (φ : IntegralWeyl R →+* E) (inj : Function.Injective φ)
    (sunit : IsUnit (φ (sourceX R))) (w : R) (h m : ℕ) (a b : Polynomial R) (L : E)
    (den : (φ (sourceX R))^h*L=φ (numerator a b))
    (p q : Polynomial (Polynomial R)) (deg : p.natDegree ≤ m) :
    p.eval₂ ((φ.comp (scalarPoly R)).comp (shiftedPosition w)) L=φ (normalForm (polyDeriv R) q) ↔
      integralRow w h m a b p=(sourceX R)^(m*(h+1))*normalForm (polyDeriv R) q := by
  let cf := scalarPoly R
  have comm (u : Polynomial R) : Commute (φ (cf u)) (φ (sourceX R)) :=
    ((Commute.all u X).map cf).map φ
  have move := congrArg φ (numerator_relation a b)
  simp only [map_mul,map_add] at move
  have eqn : φ (integralRow w h m a b p)=
      (φ (sourceX R))^(m*(h+1))*p.eval₂ ((φ.comp (scalarPoly R)).comp (shiftedPosition w)) L := by
    rw [integralRow,map_cleared_row,eval₂_eq_sum_range' _ (n:=m+1) (by omega) L]
    exact (clear_operator_row _ _ _ L h m _ move (comm a) (fun j => comm _) den).symm
  constructor
  · intro eq
    apply inj
    rw [eqn,eq,map_mul,map_pow]
  · intro eq
    apply (sunit.pow (m*(h+1))).isRegular.left
    dsimp only
    rw [←eqn,eq,map_mul,map_pow]

private theorem coeff_change (f : R →+* S) (a : Polynomial R) :
    changeCoeffs f (scalarPoly R a)=scalarPoly S (a.map f) := oreLift_coefficient .. 

private theorem source_change (f : R →+* S) : changeCoeffs f (sourceX R)=sourceX S := by
  rw [sourceX,coeff_change,map_X]

private theorem numerator_change (f : R →+* S) (a b : Polynomial R) :
    changeCoeffs f (numerator a b)=numerator (a.map f) (b.map f) := by
  simp only [numerator,map_add,map_mul,coeff_change]
  rw [show changeCoeffs f (normalVariable (polyDeriv R))=normalVariable (polyDeriv S) from oreLift_variable ..]

private theorem position_change (f : R →+* S) (w : R) (p : Polynomial R) :
    (shiftedPosition w p).map f=shiftedPosition (f w) (p.map f) := by
  change (p.comp (C w+X^2)).map f=(p.map f).comp (C (f w)+X^2)
  rw [Polynomial.map_comp,Polynomial.map_add,map_C,Polynomial.map_pow,map_X]

theorem integral_row_base_change (f : R →+* S) (w : R) (h m : ℕ) (a b : Polynomial R)
    (p : Polynomial (Polynomial R)) :
    changeCoeffs f (integralRow w h m a b p)=integralRow (f w) h m (a.map f) (b.map f) (p.map (mapRingHom f)) := by
  simp only [integralRow,map_cleared_row,numerator_change,coeff_change,map_X,position_change,coeff_map]
  rfl

#print axioms CubicDescentAssembly.PhysicalDouble.integral_row_iff
#print axioms CubicDescentAssembly.PhysicalDouble.integral_row_base_change
end
end CubicDescentAssembly.PhysicalDouble

-- DescentEnclosePolynomialRows.lean SHA256 0b823c11716986183069cee844b7aa6897108cc9a116b4486b301f9aef7ee51b

namespace CubicDescentAssembly.PhysicalDouble
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- A common finite-type coefficient ring for the two marked operator
families, the position value and the two scalar momentum numerators. -/
structure RowCoefficients (A : Subalgebra ℤ K) (w : K) (a b : Polynomial K)
    (p q : Fin 2 → Polynomial (Polynomial K)) where
  B : Subalgebra ℤ K
  contains : A≤B
  finiteType : Algebra.FiniteType ℤ B
  val : B
  left : Polynomial B
  right : Polynomial B
  input : Fin 2 → Polynomial (Polynomial B)
  output : Fin 2 → Polynomial (Polynomial B)
  val_eq : (val:K)=w
  left_eq : left.map B.val.toRingHom=a
  right_eq : right.map B.val.toRingHom=b
  input_eq : ∀ j, (input j).map (mapRingHom B.val.toRingHom)=p j
  output_eq : ∀ j, (output j).map (mapRingHom B.val.toRingHom)=q j

theorem enclose_polynomial_rows (A : Subalgebra ℤ K) (fg : Algebra.FiniteType ℤ A) (w : K)
    (a b : Polynomial K) (p q : Fin 2 → Polynomial (Polynomial K)) :
    Nonempty (RowCoefficients A w a b p q) := by
  classical
  let entries (t : Fin 2 → Polynomial (Polynomial K)) := Finset.univ.biUnion
    (fun j : Fin 2 => (t j).coeffs.biUnion (fun v => v.coeffs))
  let T := insert w ((a.coeffs ∪ b.coeffs) ∪ (entries p ∪ entries q))
  let B := A ⊔ Algebra.adjoin ℤ (↑T : Set K)
  have incl (x : K) (mem : x∈T) : x∈B :=
    (le_sup_right : Algebra.adjoin ℤ (↑T : Set K)≤B) (Algebra.subset_adjoin mem)
  let i := B.val.toRingHom
  have lift (v : Polynomial K) (all : ∀ x, x∈v.coeffs → x∈T) :
      ∃ y : Polynomial B, y.map i=v := by
    have inc : (↑v.coeffs : Set K) ⊆ B.toSubring := fun x hx => incl x (all x hx)
    exact ⟨v.toSubring B.toSubring inc,v.map_toSubring B.toSubring inc⟩
  have rows (t : Fin 2 → Polynomial (Polynomial K)) (sub : ∀ x, x∈entries t → x∈T) (j : Fin 2) :
      ∃ y : Polynomial (Polynomial B), y.map (mapRingHom i)=t j := by
    have every (n : ℕ) : ∃ c : Polynomial B, c.map i=(t j).coeff n := by
      by_cases zero : (t j).coeff n=0
      · exact ⟨0,by simp [zero]⟩
      apply lift
      intro x hx
      exact sub x (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_biUnion.mpr
        ⟨(t j).coeff n,(t j).coeff_mem_coeffs zero,hx⟩⟩)
    choose c hc using every
    refine ⟨∑ n ∈ (t j).support, monomial n (c n),?_⟩
    simp only [Polynomial.map_sum,Polynomial.map_monomial]
    change (∑ n ∈ (t j).support, monomial n ((c n).map i))=t j
    simp only [hc]
    exact (t j).sum_monomial_eq
  obtain ⟨l,hl⟩ := lift a (fun x hx => by simp [T,hx])
  obtain ⟨r,hr⟩ := lift b (fun x hx => by simp [T,hx])
  choose pp hp using rows p (fun x hx => by simp [T,hx])
  choose qq hq using rows q (fun x hx => by simp [T,hx])
  exact ⟨⟨B,le_sup_left,B.fg_iff_finiteType.mp ((A.fg_iff_finiteType.mpr fg).sup (Subalgebra.fg_adjoin_finset T)),
    ⟨w,incl w (by simp [T])⟩,l,r,pp,qq,rfl,hl,hr,hp,hq⟩⟩

#print axioms CubicDescentAssembly.PhysicalDouble.enclose_polynomial_rows
end
end CubicDescentAssembly.PhysicalDouble

-- DescentPhysicalRowCertificate.lean SHA256 888861e7e02f88a1409106b2b9b37cb6cf277590f41239cfffa51005be2da271

namespace CubicDescentAssembly.PhysicalDouble
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre BirationalBridge Polynomial
open AlgebraicAnalysis AlgebraicAnalysis.OreDivision AlgebraicAnalysis.OreAssociativity
noncomputable section
attribute [-instance] positionFieldComm
variable {k : Type*} [Field k]

def evaluatedRow (δ : OreDivisionDerivation (RatFunc k)) (w : k) (B : RatFunc k) (p : Polynomial (Polynomial k)) :
    NormalOre δ :=
  let cf : Polynomial k →+* NormalOre δ := (normalCoefficient δ).comp (position w)
  let momentum : NormalOre δ := normalCoefficient δ ((2*(RatFunc.X : RatFunc k))⁻¹)*normalVariable δ+normalCoefficient δ B
  p.eval₂ cf momentum

def sourceNormal (δ : OreDivisionDerivation (RatFunc k)) (q : Polynomial (Polynomial k)) : NormalOre δ :=
  normalForm δ (Polynomial.map (targetPolynomial (K:=k)) q)

set_option maxHeartbeats 350000 in
/-- A single polynomial identity, meaningful before specialization, detects
regularity of the given source row after the explicit physical substitution. -/
theorem polynomial_certificate_iff (δ : OreDivisionDerivation (RatFunc k))
    (compat : ∀ f : Polynomial k, targetPolynomial f.derivative=δ (targetPolynomial f))
    (two : (2:k)≠0) (w : k) (h m : ℕ) (a b : Polynomial k) (B : RatFunc k)
    (lead : 2*X*a=X^h) (res : targetPolynomial b=RatFunc.X^h*B)
    (p q : Polynomial (Polynomial k)) (deg : p.natDegree ≤ m) :
    @Eq (NormalOre δ) (evaluatedRow δ w B p) (sourceNormal δ q) ↔
      integralRow w h m a b p=(sourceX k)^(m*(h+1))*normalForm (polyDeriv k) q := by
  let i := targetPolynomial (K:=k)
  let φ : IntegralWeyl k →+* NormalOre δ := extendRegular (polyDeriv k) δ i compat
  have c (v : Polynomial k) : φ (scalarPoly k v)=normalCoefficient δ (i v) := oreLift_coefficient ..
  have d : φ (normalVariable (polyDeriv k))=normalVariable δ := oreLift_variable ..
  have row (v : Polynomial (Polynomial k)) : φ (normalForm (polyDeriv k) v)=normalForm δ (v.map i) :=
    extendRegular_normal (polyDeriv k) δ i compat v 
  have inj : Function.Injective φ := by
    intro t u eqn
    obtain ⟨v,rfl⟩ := normalForm_surjective _ t
    obtain ⟨l,rfl⟩ := normalForm_surjective _ u
    rw [row,row] at eqn
    exact congrArg _ (Polynomial.map_injective i (RatFunc.algebraMap_injective k) (normalForm_injective δ eqn))
  have ix : i X=RatFunc.X := RatFunc.algebraMap_X
  have sx : φ (sourceX k)=normalCoefficient δ RatFunc.X := (c X).trans (congrArg _ ix)
  have un : IsUnit (φ (sourceX k)) := sx ▸ (isUnit_iff_ne_zero.mpr (RatFunc.X_ne_zero (K:=k))).map (normalCoefficient δ)
  have nz : (2:RatFunc k)≠0 := by simpa only [map_ofNat] using (map_ne_zero_iff _ RatFunc.C_injective).mpr two
  have jn : 2*(RatFunc.X : RatFunc k)≠0 := mul_ne_zero nz RatFunc.X_ne_zero
  have eq := congrArg i lead
  simp only [map_mul,map_pow,map_ofNat,ix] at eq
  have av : RatFunc.X^h*(2*RatFunc.X)⁻¹=i a := by
    rw [←eq,mul_comm (2*RatFunc.X) (i a),mul_assoc,mul_inv_cancel₀ jn,mul_one]
  let L := normalCoefficient δ (2*RatFunc.X)⁻¹*normalVariable δ+normalCoefficient δ B
  have den : (φ (sourceX k))^h*L=φ (numerator a b) := by
    rw [sx,numerator,map_add,map_mul,c,c,d,←map_pow]
    dsimp only [L]
    rw [mul_add,←mul_assoc,←map_mul,av,←map_mul,←res]
  have cf : (φ.comp (scalarPoly k)).comp (shiftedPosition w)=(normalCoefficient δ).comp (position w) := by
    apply Polynomial.ringHom_ext
    · intro v
      change φ (scalarPoly k ((shiftedPosition w) (C v)))=normalCoefficient δ (position w (C v))
      rw [show (shiftedPosition w) (C v)=C v from eval₂_C ..,c,show i (C v)=RatFunc.C v from RatFunc.algebraMap_C v,
        show position w (C v)=RatFunc.C v from eval₂_C ..]
    · change φ (scalarPoly k ((shiftedPosition w) X))=normalCoefficient δ (position w X)
      rw [show (shiftedPosition w) X=C w+X^2 from eval₂_X ..,c,map_add,map_pow,ix,
        show i (C w)=RatFunc.C w from RatFunc.algebraMap_C w,show position w X=RatFunc.C w+RatFunc.X^2 from eval₂_X ..]
  have statement := integral_row_iff φ inj un w h m a b L den p q deg
  rw [cf,row] at statement
  exact statement

variable [CharZero k]

omit [CharZero k] in
private theorem finite_polar_denominator (ts : List (ℕ × k)) :
    ∃ (n : ℕ) (b : Polynomial k), polar ts=targetPolynomial b/RatFunc.X^n := by
  induction ts with
  | nil => exact ⟨0,0,by simp [polar,principalTerms]⟩
  | cons t ts ih =>
    obtain ⟨n,b,eq⟩ := ih
    refine ⟨n+(t.1+1),C t.2*X^n+b*X^(t.1+1),?_⟩
    change RatFunc.C t.2/RatFunc.X^(t.1+1)+polar ts=_
    rw [eq,map_add,map_mul,map_mul,map_pow,map_pow,
      show targetPolynomial (C t.2)=RatFunc.C t.2 from RatFunc.algebraMap_C t.2,
      show targetPolynomial (X : Polynomial k)=RatFunc.X from RatFunc.algebraMap_X,pow_add]
    field_simp [RatFunc.X_ne_zero]
    rw [pow_add,pow_succ]
    ring

theorem physical_polar_denominators (ts : List (ℕ × k)) :
    ∃ (h : ℕ) (a b : Polynomial k), 2*X*a=X^h ∧
      targetPolynomial b=RatFunc.X^h*(scale k*polar ts) := by
  obtain ⟨n,q,rep⟩ := finite_polar_denominator ts
  let half := (2:k)⁻¹
  have halfEq : 2*C half=1 := by
    rw [show (2 : Polynomial k)=C (2:k) from (map_ofNat _ _).symm,←map_mul,mul_inv_cancel₀ (by norm_num : (2:k)≠0),map_one]
  refine ⟨n+1,C half*X^n,C half*q,?_,?_⟩
  · calc 2*X*(C half*X^n)=(2*C half)*X^n*X := by ring
         _ = _ := by rw [halfEq,one_mul,pow_succ]
  · rw [map_mul,show targetPolynomial (C half)=RatFunc.C half from RatFunc.algebraMap_C half,rep,scale,pow_succ]
    dsimp only [half]
    rw [map_inv₀,map_ofNat]
    field_simp [RatFunc.X_ne_zero]

/-- Starting from the single actual physical mark, both regular source
identities hold in the ordinary polynomial Weyl algebra. Every scalar,
coefficient, bound and denominator exponent in these identities is finite. -/
theorem marked_polynomial_certificates [IsAlgClosed k] {ι : BaseLine →+* k} {r : k}
    {u v : positionField} {P Q : longitudinal} (M : MarkedPhysicalAffinePair ι r u v P Q) (unit : Q*P-P*Q=1) :
    ∃ (h : ℕ) (a b : Polynomial k) (p q : Polynomial (Polynomial k)), 2*X*a=X^h ∧
      integralRow M.w h M.p.natDegree a b M.p=(sourceX k)^(M.p.natDegree*(h+1))*normalForm (polyDeriv k) p ∧
      integralRow M.w h M.q.natDegree a b M.q=(sourceX k)^(M.q.natDegree*(h+1))*normalForm (polyDeriv k) q := by
  obtain ⟨ts,p,q,hp,hq⟩ := marked_pair_polynomial_source_rows M unit
  obtain ⟨h,a,b,ha,hb⟩ := physical_polar_denominators ts
  have compat (f : Polynomial k) : targetPolynomial f.derivative=rationalOre k (targetPolynomial f) := by
    change _=targetRationalDerivative (targetPolynomial f)
    simp [targetRationalDerivative,targetPolynomial,RatFunc.num_algebraMap,RatFunc.denom_algebraMap]
  exact ⟨h,a,b,p,q,ha,
    (polynomial_certificate_iff _ compat (by norm_num) M.w h _ a b _ ha hb M.p p le_rfl).mp hp.symm,
    (polynomial_certificate_iff _ compat (by norm_num) M.w h _ a b _ ha hb M.q q le_rfl).mp hq.symm⟩

#print axioms CubicDescentAssembly.PhysicalDouble.polynomial_certificate_iff
#print axioms CubicDescentAssembly.PhysicalDouble.physical_polar_denominators
#print axioms CubicDescentAssembly.PhysicalDouble.marked_polynomial_certificates
end
end CubicDescentAssembly.PhysicalDouble
