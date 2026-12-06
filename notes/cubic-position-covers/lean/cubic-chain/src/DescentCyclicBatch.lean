-- Generated from the local cyclic source files by pack_cyclic.py.
import DescentOriginalCube
import CubicComponentBalance
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic
import CubicRegularLineBalance
import CubicPositionLine
import Mathlib.Algebra.MvPolynomial.Funext
import CubicCyclicMark
import DescentTripleTarget
import CubicFibreOrders
import CubicCoveredMarks
import CubicBothOmitted
namespace CubicDescentAssembly
#print axioms infinity_index_base_change
#print axioms original_infinity_triple_cube
end CubicDescentAssembly

-- DescentCubeOrder.lean SHA256 24a9f02c047a88b6dc478a126e694629a574fad4525f4fe01dd7fd82dd3530cb

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance
noncomputable section
variable {K : Type*} [Field K]

private theorem split_common_power (a : K) (P : K[X]) (pn : P ≠ 0) (n : ℕ)
    (le : n ≤ P.rootMultiplicity a) :
    ∃ U : K[X], P=(X-C a)^n*U ∧ (n=P.rootMultiplicity a → U.eval a ≠ 0) := by
  obtain ⟨R,eqn,rem⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn a
  refine ⟨(X-C a)^(P.rootMultiplicity a-n)*R,?_,?_⟩
  · rw [← mul_assoc,← pow_add,Nat.add_sub_of_le le]
    exact eqn
  · intro equal
    simp only [← equal,Nat.sub_self,pow_zero,one_mul]
    exact fun hz => rem (dvd_iff_isRoot.mpr hz)

/-- Order of the homogeneous quadratic over any residue field on which it is
anisotropic. A tied numerator/denominator order is included. -/
theorem cube_quadratic_order
    (anis : ∀ x y : K, (x ≠ 0 ∨ y ≠ 0) → x^2-3*x*y+3*y^2 ≠ 0)
    (a : K) (N D : K[X]) (nn : N ≠ 0) (dn : D ≠ 0) :
    let F := N^2-3*N*D+3*D^2
    F ≠ 0 ∧ F.rootMultiplicity a = 2*min (N.rootMultiplicity a) (D.rootMultiplicity a) := by
  intro F
  let m := min (N.rootMultiplicity a) (D.rootMultiplicity a)
  let G := (X-C a)^m
  obtain ⟨U,nu,ue⟩ := split_common_power a N nn m (min_le_left _ _)
  obtain ⟨V,dv,ve⟩ := split_common_power a D dn m (min_le_right _ _)
  have one : U.eval a ≠ 0 ∨ V.eval a ≠ 0 := by
    rcases le_total (N.rootMultiplicity a) (D.rootMultiplicity a) with h|h
    · exact Or.inl (ue (min_eq_left h))
    · exact Or.inr (ve (min_eq_right h))
  let H := U^2-3*U*V+3*V^2
  have regular : H.eval a ≠ 0 := by simpa [H] using anis _ _ one
  have hn : H ≠ 0 := by intro z; simp [z] at regular
  have gn : G ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have fac : F=G^2*H := by
    change N^2-3*N*D+3*D^2=G^2*(U^2-3*U*V+3*V^2)
    change N=G*U at nu
    change D=G*V at dv
    rw [nu,dv]
    ring
  have prod := mul_ne_zero (pow_ne_zero 2 gn) hn
  refine ⟨fac.symm ▸ prod,?_⟩
  rw [fac,rootMultiplicity_mul prod,rootMultiplicity_eq_zero regular,add_zero]
  change (((X-C a)^m)^2).rootMultiplicity a = 2*m
  rw [← pow_mul,rootMultiplicity_X_sub_C_pow,mul_comm]

/-- The numerator for (1−N/D)^3−1. Its denominator is D³. -/
def cubeDifference (N D : K[X]) := (D-N)^3-D^3

/-- At each component the order of the single target observable is a strictly
increasing function of the order of N/D. -/
theorem cube_difference_order
    (anis : ∀ x y : K, (x ≠ 0 ∨ y ≠ 0) → x^2-3*x*y+3*y^2 ≠ 0)
    (a : K) (N D : K[X]) (nn : N ≠ 0) (dn : D ≠ 0) :
    cubeDifference N D ≠ 0 ∧ fractionOrder a (cubeDifference N D) (D^3) =
      fractionOrder a N D + 2*min (fractionOrder a N D) 0 := by
  obtain ⟨qn,qo⟩ := cube_quadratic_order anis a N D nn dn
  let F := N^2-3*N*D+3*D^2
  have identity : cubeDifference N D=(-1 : K[X])*(N*F) := by unfold cubeDifference F; ring
  have prod := mul_ne_zero nn qn
  have all := mul_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : K[X])≠0)) prod
  refine ⟨identity.symm ▸ all,?_⟩
  have minus : ((-1 : K[X]).rootMultiplicity a)=0 := by
    exact rootMultiplicity_eq_zero (by simp [IsRoot])
  have dp : (D^3).rootMultiplicity a=3*D.rootMultiplicity a := by
    rw [pow_succ,pow_succ,pow_one,rootMultiplicity_mul (mul_ne_zero (mul_ne_zero dn dn) dn),
      rootMultiplicity_mul (mul_ne_zero dn dn)]
    omega
  unfold fractionOrder
  rw [identity,rootMultiplicity_mul all,minus,zero_add,rootMultiplicity_mul prod,qo,dp]
  omega

theorem cube_difference_detects_distinct_orders
    (anis : ∀ x y : K, (x ≠ 0 ∨ y ≠ 0) → x^2-3*x*y+3*y^2 ≠ 0)
    (a b : K) (N D : K[X]) (nn : N ≠ 0) (dn : D ≠ 0)
    (distinct : fractionOrder a N D ≠ fractionOrder b N D) :
    fractionOrder a (cubeDifference N D) (D^3) ≠ fractionOrder b (cubeDifference N D) (D^3) := by
  rw [(cube_difference_order anis a N D nn dn).2,(cube_difference_order anis b N D nn dn).2]
  omega

#print axioms cube_quadratic_order
#print axioms cube_difference_order
#print axioms cube_difference_detects_distinct_orders
end
end CubicDescentAssembly

-- DescentCubeBalance.lean SHA256 680a0057013123c127f109f6fc8ab78c6e994bcb1f3b78c39374f83a5b0e13b5

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart
noncomputable section
attribute [-instance] positionFieldComm

private theorem residue_quadratic (r : LineField) : r^2-3*r+3 ≠ 0 := by
  obtain ⟨p,d,hd,rfl⟩ := IsFractionRing.div_surjective BasePolys r
  let f := algebraMap BasePolys LineField
  have dn := mem_nonZeroDivisors_iff_ne_zero.mp hd
  have nz : f d ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective BasePolys LineField)).mpr dn
  intro zero
  change (f p/f d)^2-3*(f p/f d)+3=0 at zero
  field_simp at zero
  have eqn : p^2-3*p*d+3*d^2=0 := by
    apply (IsFractionRing.injective BasePolys LineField)
    change f _=f _
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero]
    linear_combination zero
  have sample : ∃ x : Fin 1 → ℚ, MvPolynomial.eval x d ≠ 0 := by
    by_contra! no
    apply dn
    exact MvPolynomial.funext fun x => (no x).trans (map_zero _).symm
  obtain ⟨x,atD⟩ := sample
  have h := congrArg (MvPolynomial.eval x) eqn
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] at h
  nlinarith [sq_nonneg (2*MvPolynomial.eval x p-3*MvPolynomial.eval x d),sq_pos_of_ne_zero atD]

/-- The generic component residue field ℚ(q) cannot annul the homogeneous
quadratic at a nontrivial residue pair. -/
theorem component_quadratic_anisotropic (a b : LineField) (live : a ≠ 0 ∨ b ≠ 0) :
    a^2-3*a*b+3*b^2 ≠ 0 := by
  by_cases bn : b=0
  · subst b
    simp at live
    simpa using pow_ne_zero 2 live
  · intro h
    apply residue_quadratic (a/b)
    field_simp
    linear_combination h

def physicalLine : A →+* SourceLine :=
  positionLineEquiv.toRingHom.comp (positionInclusion.comp chartToRegular)

theorem physicalLine_chart (a : A) : embedLine (physicalLine a)=embedChart (coefficient a) := by
  change ((positionLineEquiv.symm (positionLineEquiv (positionInclusion (chartToRegular a)))) :
    positionField).val=_
  rw [positionLineEquiv.symm_apply_apply]
  rfl

def onLine : A →+* Polynomial LineField :=
  (Polynomial.mapRingHom (algebraMap BasePolys LineField)).comp lineCoordinate.toRingHom

/-- A single marked cube cannot belong to the actual regular pair field when
its source coordinate has different component orders. The coordinate itself
need not belong to that field. -/
theorem marked_cube_unbalanced (N D : A) (nn : onLine N ≠ 0) (dn : onLine D ≠ 0)
    (s : SourceLine) (expr : physicalLine N = physicalLine D*s)
    (split : fractionOrder 0 (onLine N) (onLine D) ≠
      fractionOrder (2/(3*lineQ)) (onLine N) (onLine D))
    (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    embedLine ((1-s)^3) ∉ generatedOverParameter (embedChart P) (embedChart Q) := by
  intro mem
  let U := (D-N)^3-D^3
  let V := D^3
  have numer : onLine U=cubeDifference (onLine N) (onLine D) := by
    simp [U,cubeDifference]
  have un : U ≠ 0 := by
    intro z
    exact (cube_difference_order component_quadratic_anisotropic 0 _ _ nn dn).1
      (numer.symm.trans (z ▸ map_zero _))
  have vn : V ≠ 0 := pow_ne_zero 3 (fun z => dn (z ▸ map_zero _))
  have frac : embedChart (coefficient V)*embedLine ((1-s)^3-1) = embedChart (coefficient U) := by
    rw [← physicalLine_chart,← physicalLine_chart,← map_mul]
    apply congrArg embedLine
    simp only [U,V,map_pow,map_sub,expr]
    ring
  have member : embedLine ((1-s)^3-1) ∈ generatedOverParameter (embedChart P) (embedChart Q) := by
    rw [map_sub,map_one]
    exact Subfield.sub_mem _ mem (Subfield.one_mem _)
  have equal := regular_pair_requires_line_balance (RingHom.id LineField) P Q unit U V un vn _ frac member
  simp only [Polynomial.map_id,RingHom.id_apply] at equal
  change fractionOrder 0 (onLine U) (onLine V) = fractionOrder (2/(3*lineQ)) (onLine U) (onLine V) at equal
  rw [numer,show onLine V=(onLine D)^3 from map_pow onLine D 3] at equal
  exact cube_difference_detects_distinct_orders component_quadratic_anisotropic _ _ _ _ nn dn split equal

#print axioms component_quadratic_anisotropic
#print axioms physicalLine_chart
#print axioms marked_cube_unbalanced
end
end CubicDescentAssembly

-- DescentScaledCube.lean SHA256 ee4e51f797f964052d1fa1315e7f5c36c3c80c2435fd008b69aef2154b7bc14e

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart
noncomputable section
attribute [-instance] positionFieldComm

private def parameterPoly : Polynomial ℚ →+* A := Polynomial.eval₂RingHom MvPolynomial.C (x*y)

private theorem agree_on_variable {R : Type*} [Ring R] (f g : Polynomial ℚ →+* R)
    (same : f X=g X) : f=g := by
  apply Polynomial.ringHom_ext _ same
  intro a
  exact DFunLike.congr_fun (Subsingleton.elim (f.comp C) (g.comp C)) a

theorem physical_x_parameter : physicalLine x = (RatFunc.X : SourceLine)⁻¹ := by
  apply embedLine.injective
  rw [physicalLine_chart,map_inv₀]
  have t : embedLine (RatFunc.X : SourceLine)=genericPosition := by
    rw [← line_parameter,← positionLine_coordinate]
    change ((positionLineEquiv.symm (positionLineEquiv _)) : positionField).val=_
    rw [positionLineEquiv.symm_apply_apply,pencil_x]
    rfl
  rw [t,genericPosition,inv_inv]

theorem physical_base_polynomial (p : Polynomial ℚ) :
    physicalLine (inParameter p)=RatFunc.C (algebraMap (Polynomial ℚ) BaseLine p) := by
  let f := physicalLine.comp parameterPoly
  let g := (RatFunc.C : BaseLine →+* SourceLine).comp (algebraMap (Polynomial ℚ) BaseLine)
  have eqn : f=g := by
    apply agree_on_variable
    change physicalLine (Polynomial.eval₂ _ _ X)=_
    rw [eval₂_X]
    change physicalLine (x*y) = RatFunc.C (RatFunc.X : BaseLine)
    apply embedLine.injective
    rw [physicalLine_chart,embedLine_base]
  exact DFunLike.congr_fun eqn p

private theorem on_x : onLine x=X := by simp [onLine,lineCoordinate,x,MvPolynomial.finSuccEquiv_X_zero]

private theorem line_parameter_shape : onLine (x*y)=parameter lineQ := by
  have on_q : onLine q=C lineQ := by
    change (((MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (Fin.succ (0 : Fin 1))))).map _)=_
    rw [MvPolynomial.finSuccEquiv_X_succ,map_C]
    rfl
  change onLine (x*(2-3*x*q))=_
  rw [map_mul,map_sub,map_ofNat,map_mul,map_mul,map_ofNat,on_x,on_q]
  simp only [parameter,map_mul,map_ofNat]
  ring

private theorem base_balanced (p : Polynomial ℚ) :
    (onLine (parameterPoly p)).rootMultiplicity 0 =
    (onLine (parameterPoly p)).rootMultiplicity (2/(3*lineQ)) := by
  letI : CharZero BasePolys := charZero_of_injective_ringHom (MvPolynomial.C_injective (R := ℚ) (σ := Fin 1))
  letI : CharZero LineField := charZero_of_injective_algebraMap (IsFractionRing.injective BasePolys LineField)
  have nq : lineQ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BasePolys LineField)).mpr
    (MvPolynomial.X_ne_zero (0 : Fin 1))
  let g := (Polynomial.eval₂RingHom C (parameter lineQ)).comp (Polynomial.mapRingHom (Rat.castHom LineField))
  have eqn : onLine.comp parameterPoly = g := by
    apply agree_on_variable
    simpa [parameterPoly,g] using line_parameter_shape
  have e : onLine (parameterPoly p)=(p.map (Rat.castHom LineField)).comp (parameter lineQ) :=
    DFunLike.congr_fun eqn p
  rw [e]
  exact scalar_balance _ nq _

private theorem onLine_live (p : Polynomial ℚ) (hp : p ≠ 0) : onLine (parameterPoly p) ≠ 0 := by
  intro z
  have i := Polynomial.map_injective _ (IsFractionRing.injective BasePolys LineField)
  have phys : parameterPoly p=0 := lineCoordinate.injective
    ((i (z.trans (Polynomial.map_zero _).symm)).trans lineCoordinate.map_zero.symm)
  apply (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr ((map_ne_zero_iff
    (algebraMap (Polynomial ℚ) BaseLine) (RatFunc.algebraMap_injective ℚ)).mpr hp)
  rw [← physical_base_polynomial]
  change physicalLine (parameterPoly p)=0
  rw [phys,map_zero]

/-- For every nonzero scalar in ℚ(r), both source orientations of the
normalized cube are excluded in the division field generated by a regular
unit pair. The parameter in this statement is the existing t=1/x. -/
theorem scaled_cube_excluded (c : BaseLine) (cn : c ≠ 0) (P Q : longitudinal)
    (unit : Q*P-P*Q=1) :
    (embedLine ((1-RatFunc.X*RatFunc.C c : SourceLine)^3) ∉
      generatedOverParameter (embedChart P) (embedChart Q)) ∧
    (embedLine ((1-RatFunc.X⁻¹*RatFunc.C c : SourceLine)^3) ∉
      generatedOverParameter (embedChart P) (embedChart Q)) := by
  let n := parameterPoly c.num
  let d := parameterPoly c.denom
  have nn := onLine_live c.num (RatFunc.num_ne_zero cn)
  have dn := onLine_live c.denom c.denom_ne_zero
  have bn := base_balanced c.num
  have bd := base_balanced c.denom
  have rel : physicalLine n = physicalLine d * RatFunc.C c := by
    change physicalLine (inParameter c.num) = physicalLine (inParameter c.denom) * RatFunc.C c
    rw [physical_base_polynomial,physical_base_polynomial,← map_mul]
    apply congrArg RatFunc.C
    have nd : (algebraMap (Polynomial ℚ) BaseLine c.denom) ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mpr c.denom_ne_zero
    have eqn := (div_eq_iff nd).mp (RatFunc.num_div_denom c)
    exact eqn.trans (mul_comm _ _)
  letI : CharZero BasePolys := charZero_of_injective_ringHom (MvPolynomial.C_injective (R := ℚ) (σ := Fin 1))
  letI : CharZero LineField := charZero_of_injective_algebraMap (IsFractionRing.injective BasePolys LineField)
  have nq : lineQ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective BasePolys LineField)).mpr
    (MvPolynomial.X_ne_zero (0 : Fin 1))
  have xx := position_orders lineQ nq 1
  simp only [pow_one] at xx
  have xn : (RatFunc.X : SourceLine) ≠ 0 := RatFunc.X_ne_zero
  constructor
  · apply marked_cube_unbalanced n (x*d) nn (by rw [map_mul,on_x]; exact mul_ne_zero X_ne_zero dn) _ _ _ P Q unit
    · rw [map_mul,physical_x_parameter,rel]
      field_simp
    · rw [map_mul,on_x]
      unfold fractionOrder
      rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero dn),rootMultiplicity_mul (mul_ne_zero X_ne_zero dn),
        xx.1,xx.2]
      change (onLine n).rootMultiplicity 0 = (onLine n).rootMultiplicity (2/(3*lineQ)) at bn
      change (onLine d).rootMultiplicity 0 = (onLine d).rootMultiplicity (2/(3*lineQ)) at bd
      rw [bn,bd]
      dsimp only [n,d]
      push_cast
      first | omega | (trace_state; omega)
  · apply marked_cube_unbalanced (x*n) d (by rw [map_mul,on_x]; exact mul_ne_zero X_ne_zero nn) dn _ _ _ P Q unit
    · rw [map_mul,physical_x_parameter,rel]
      ring
    · rw [map_mul,on_x]
      unfold fractionOrder
      rw [rootMultiplicity_mul (mul_ne_zero X_ne_zero nn),rootMultiplicity_mul (mul_ne_zero X_ne_zero nn),
        xx.1,xx.2]
      change (onLine n).rootMultiplicity 0 = (onLine n).rootMultiplicity (2/(3*lineQ)) at bn
      change (onLine d).rootMultiplicity 0 = (onLine d).rootMultiplicity (2/(3*lineQ)) at bd
      rw [bn,bd]
      dsimp only [n,d]
      push_cast
      first | omega | (trace_state; omega)

#print axioms physical_x_parameter
#print axioms physical_base_polynomial
#print axioms scaled_cube_excluded
end
end CubicDescentAssembly

-- DescentFiniteCentres.lean SHA256 6cf2eca7d53dff5ed475827589c59e668ba0ac59faedda8005307441d2d54b32

namespace CubicDescentAssembly
open Polynomial IntermediateField
noncomputable section
variable {k K : Type*} [Field k] [Field K] [CharZero k] [CharZero K]

/-- A degree-at-most-three fibre of multiplicity three has just its displayed
linear factor, with a nonzero scalar. -/
theorem full_triple_fibre {k : Type*} [Field k] (F : Polynomial k) (z : k)
    (cap : F.natDegree ≤ 3) (triple : F.rootMultiplicity z=3) :
    ∃ l : k, l ≠ 0 ∧ F=C l*(X-C z)^3 := by
  have nz : F ≠ 0 := by intro zero; simp [zero] at triple
  obtain ⟨G,fac,_⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nz z
  rw [triple] at fac
  have gn : G ≠ 0 := fun h => nz (fac.trans (by simp [h]))
  have deg := congrArg natDegree fac
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) gn,natDegree_pow,natDegree_X_sub_C] at deg
  have c := eq_C_of_natDegree_eq_zero (show G.natDegree=0 by omega)
  exact ⟨_,fun zero => gn (c.trans (by simp [zero])),
    fac.trans ((congrArg (fun f => (X-C z)^3*f) c).trans (mul_comm _ _))⟩

/-- If zero is a rational triple and z is a distinct geometric finite triple,
z descends. The first two coefficient rows of the pencil have rank at most
one; their ratio on the geometric triple fibre gives z over the base. -/
theorem second_finite_centre (ι : k →+* K) (N D : Polynomial k)
    (a b c : k) (cn : c ≠ 0) (first : C a*N+C b*D=C c*X^3)
    (p q l z : K) (ln : l ≠ 0) (zn : z ≠ 0)
    (second : C p*N.map ι + C q*D.map ι = C l*(X-C z)^3) :
    ∃ s : k, ι s=z := by
  have live : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! dead
    exact (mul_ne_zero (C_ne_zero.mpr cn) (pow_ne_zero 3 X_ne_zero))
      (by simpa [dead.1,dead.2] using first.symm)
  have f0 := congrArg (fun F : Polynomial k => F.coeff 0) first
  have f1 := congrArg (fun F : Polynomial k => F.coeff 1) first
  simp only [coeff_add,coeff_C_mul,coeff_X_pow] at f0 f1
  norm_num at f0 f1
  have minor : N.coeff 0*D.coeff 1-D.coeff 0*N.coeff 1=0 := by
    rcases live with an|bn
    · apply mul_left_cancel₀ an
      linear_combination D.coeff 1*f0-D.coeff 0*f1
    · apply mul_left_cancel₀ bn
      linear_combination N.coeff 0*f1-N.coeff 1*f0
  have mk := congrArg ι minor
  simp only [map_sub,map_mul,map_zero] at mk
  have expansion : C l*(X-C z)^3=C l*X^3+C (-3*l*z)*X^2+
      C (3*l*z^2)*X+C (-l*z^3) := by
    simp only [map_neg,map_mul,map_pow,map_ofNat]
    ring
  rw [expansion] at second
  have v0 := congrArg (fun F : Polynomial K => F.coeff 0) second
  have v1 := congrArg (fun F : Polynomial K => F.coeff 1) second
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_map] at v0 v1
  norm_num at v0 v1
  have factor := mul_ne_zero ln (pow_ne_zero 2 zn)
  have ratio (a b : k) (bn : b ≠ 0) (h : l*z^2*(3*ι a+z*ι b)=0) :
      ι (-3*a/b)=z := by
    have eqn := (mul_eq_zero.mp h).resolve_left factor
    rw [map_div₀,map_mul,map_neg,map_ofNat]
    apply (div_eq_iff ((map_ne_zero_iff ι ι.injective).mpr bn)).mpr
    linear_combination -eqn
  by_cases nn : N.coeff 1 ≠ 0
  · refine ⟨_,ratio (N.coeff 0) (N.coeff 1) nn ?_⟩
    linear_combination -(ι (N.coeff 0))*v1+(ι (N.coeff 1))*v0+q*mk
  · have dn : D.coeff 1 ≠ 0 := by
      intro zero
      have n0 := not_ne_iff.mp nn
      have rhs : (3 : K)*l*z^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ln) (pow_ne_zero _ zn)
      exact rhs (by simpa [zero,n0] using v1.symm)
    refine ⟨_,ratio (D.coeff 0) (D.coeff 1) dn ?_⟩
    linear_combination -(ι (D.coeff 0))*v1+(ι (D.coeff 1))*v0-p*mk

/-- The ratio of any two base-field projective fibres belongs to the very
same target field as the reduced rational function. -/
theorem pencil_ratio_mem (v : RatFunc k) (a b c d : k) :
    let A := algebraMap (Polynomial k) (RatFunc k)
    A (C a*v.num+C b*v.denom) / A (C c*v.num+C d*v.denom) ∈ positionSpan v := by
  intro A
  let S := positionSpan v
  have mem : v ∈ S := IntermediateField.subset_adjoin k _ (Set.mem_singleton v)
  have dn : A v.denom ≠ 0 := (map_ne_zero_iff A (RatFunc.algebraMap_injective k)).mpr v.denom_ne_zero
  have normalized (s t : k) : A (C s*v.num+C t*v.denom) / A v.denom ∈ S := by
    rw [map_add,map_mul,map_mul,add_div,mul_div_assoc,mul_div_cancel_right₀ _ dn]
    change RatFunc.C s * (algebraMap _ _ v.num/algebraMap _ _ v.denom) + RatFunc.C t ∈ S
    rw [RatFunc.num_div_denom]
    exact S.add_mem (S.mul_mem (S.algebraMap_mem s) mem) (S.algebraMap_mem t)
  have h := S.div_mem (normalized a b) (normalized c d)
  rwa [div_div_div_cancel_right₀ dn] at h

#print axioms full_triple_fibre
#print axioms second_finite_centre
#print axioms pencil_ratio_mem
end
end CubicDescentAssembly

-- DescentZeroCube.lean SHA256 bbe7b7ec6e4ace150ea6674b64856fd574c65e0889085f7d4e0027a2dc4cc33a

namespace CubicDescentAssembly
open Polynomial IntermediateField CubicRamification
open CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm

theorem finite_index_base_change {k K : Type*} [Field k] [Field K] (ι : k →+* K)
    (N D : Polynomial k) (a : k) :
    fibreIndex (N.map ι) (D.map ι) (ι a)=fibreIndex N D a := by
  have ord (F : Polynomial k) := Polynomial.eq_rootMultiplicity_map (p := F) ι.injective a
  by_cases pole : D.eval a=0
  · simpa [fibreIndex,eval_map_apply,pole] using (ord D).symm
  · have lifted : ι (D.eval a) ≠ 0 := (map_ne_zero_iff ι ι.injective).mpr pole
    have mapped : (D.map ι).eval (ι a) ≠ 0 := by simpa only [eval_map_apply] using lifted
    simpa only [fibreIndex,ite_eq_right mapped,ite_eq_right pole,eval_map_apply,
      Polynomial.map_sub,Polynomial.map_mul,map_C,map_div₀] using
        (ord (N-C (N.eval a/D.eval a)*D)).symm

private theorem triple_member {k : Type*} [Field k] (N D : Polynomial k) (z : k)
    (cap : max N.natDegree D.natDegree ≤ 3) (triple : fibreIndex N D z=3) :
    ∃ a b l : k, l ≠ 0 ∧ C a*N+C b*D=C l*(X-C z)^3 := by
  by_cases pole : D.eval z=0
  · have t : D.rootMultiplicity z=3 := by simpa only [fibreIndex,if_pos pole] using triple
    obtain ⟨l,ln,h⟩ := full_triple_fibre D z ((le_max_right _ _).trans cap) t
    exact ⟨0,1,l,ln,by simpa using h⟩
  · let b := N.eval z/D.eval z
    have t : (N-C b*D).rootMultiplicity z=3 := by simpa only [fibreIndex,if_neg pole,b] using triple
    have bound := (natDegree_sub_le N (C b*D)).trans
      ((max_le_max_left _ (natDegree_C_mul_le b D)).trans cap)
    obtain ⟨l,ln,h⟩ := full_triple_fibre _ z bound t
    exact ⟨1,-b,l,ln,by simpa only [map_one,one_mul,map_neg,neg_mul,← sub_eq_add_neg] using h⟩

/-- Source zero and a finite nonzero point are triple. The normalized cube
is obtained by the ratio of two actual base-field fibres, without assuming
that a change of source coordinate acts on the global operator algebra. -/
theorem original_zero_triple_cube {K : Type*} [Field K] [CharZero K]
    (ι : BaseLine →+* K) (u : positionField)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (zero : fibreIndex ((positionLineEquiv u).num.map ι) ((positionLineEquiv u).denom.map ι) 0=3)
    (z : K) (zn : z ≠ 0)
    (other : fibreIndex ((positionLineEquiv u).num.map ι) ((positionLineEquiv u).denom.map ι) z=3) :
    ∃ s : BaseLine, s ≠ 0 ∧ ι s=z ∧
      embedLine ((1-RatFunc.X⁻¹*RatFunc.C s : SourceLine)^3) ∈ targetPositions u := by
  let v := positionLineEquiv u
  have e0 := finite_index_base_change ι v.num v.denom 0
  rw [map_zero,zero] at e0
  obtain ⟨a,b,c,cn,first⟩ := triple_member _ _ _ degree.le e0.symm
  simp only [map_zero,sub_zero] at first
  have after : max (v.num.map ι).natDegree (v.denom.map ι).natDegree ≤ 3 := by
    simpa only [natDegree_map_eq_of_injective ι.injective] using degree.le
  obtain ⟨p,q,l,ln,second⟩ := triple_member _ _ _ after other
  obtain ⟨s,sz⟩ := second_finite_centre ι v.num v.denom a b c cn first p q l z ln zn second
  have sn : s ≠ 0 := fun e => zn (sz.symm.trans (e ▸ map_zero ι))
  have es := finite_index_base_change ι v.num v.denom s
  rw [sz,other] at es
  obtain ⟨d,e,f,fn,last⟩ := triple_member _ _ _ degree.le es.symm
  have ratio := pencil_ratio_mem v d e a b
  dsimp only at ratio
  rw [first,last,map_mul,map_mul,map_pow,map_pow,map_sub,RatFunc.algebraMap_X,
    RatFunc.algebraMap_C,RatFunc.algebraMap_C,RatFunc.algebraMap_C] at ratio
  let S := positionSpan v
  have scaled := S.div_mem (S.mul_mem ratio (S.algebraMap_mem c)) (S.algebraMap_mem f)
  change (RatFunc.C f*(RatFunc.X-RatFunc.C s)^3/(RatFunc.C c*RatFunc.X^3)*
    RatFunc.C c/RatFunc.C f : SourceLine) ∈ S at scaled
  have cn' := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr cn
  have fn' := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr fn
  have xn : (RatFunc.X : SourceLine) ≠ 0 := RatFunc.X_ne_zero
  have identity : (RatFunc.C f*(RatFunc.X-RatFunc.C s)^3/(RatFunc.C c*RatFunc.X^3)*
    RatFunc.C c/RatFunc.C f : SourceLine)=(1-RatFunc.X⁻¹*RatFunc.C s)^3 := by
    field_simp
    <;> ring
  rw [identity] at scaled
  refine ⟨s,sn,sz,?_⟩
  rw [← target_line_image]
  exact ⟨_,scaled,rfl⟩

#print axioms finite_index_base_change
#print axioms original_zero_triple_cube
end
end CubicDescentAssembly

-- DescentInteriorTriples.lean SHA256 f5c4921c5bed526d2e3bc8390e31b37e0a5dcab9470b589c9b5931859c21329e

namespace CubicDescentAssembly
open Polynomial CubicRamification
open CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- A cubic fibre has total multiplicity three. The two removed marks
of index at most one cannot exhaust any fibre. -/
theorem simple_marks_cover (N D : Polynomial K) (dn : D ≠ 0)
    (nc : ∀ b : K, N-C b*D ≠ 0) (red : ∀ a : K, D.eval a=0 → N.eval a ≠ 0)
    (degree : max N.natDegree D.natDegree=3)
    (zero : fibreIndex N D 0 ≤ 1) (inf : infinityIndex N D ≤ 1)
    (b : Option K) : ∃ a : K, a ≠ 0 ∧ fibreValue N D a=b := by
  classical
  let F := CubicComponentBalance.pointFactor N D b
  have nz : F ≠ 0 := by cases b with | none => exact dn | some y => exact nc y
  have deg : 2 ≤ F.natDegree := by
    by_contra! small
    have low : F.natDegree < max N.natDegree D.natDegree := by omega
    have eqn := infinity_fibre_order N D dn nc b low
    change infinityIndex N D = max N.natDegree D.natDegree-F.natDegree at eqn
    omega
  by_contra no
  have only (a : K) (ha : a ∈ F.roots) : 0=a := by
    by_contra diff
    exact no ⟨a,Ne.symm diff,(finite_fibre_index N D a b (red a) ((mem_roots nz).mp ha)).1⟩
  have total : F.roots.count 0=F.roots.card := Multiset.count_eq_card.mpr only
  rw [count_roots,IsAlgClosed.card_roots_eq_natDegree] at total
  have pos : 0 < F.rootMultiplicity 0 := by omega
  have index := (finite_fibre_index N D 0 b (red 0) ((rootMultiplicity_pos nz).mp pos)).2
  change fibreIndex N D 0=F.rootMultiplicity 0 at index
  omega

private theorem sum_count_bound [DecidableEq K] (m : Multiset K) (s : Finset K) :
    ∑ a ∈ s, m.count a ≤ m.card := by
  classical
  have pad : (∑ a ∈ m.toFinset, m.count a) = ∑ a ∈ s ∪ m.toFinset, m.count a := by
    apply Finset.sum_subset Finset.subset_union_right
    intro a _ no
    exact Multiset.count_eq_zero.mpr (fun yes => no (Multiset.mem_toFinset.mpr yes))
  calc
    _ ≤ ∑ a ∈ s ∪ m.toFinset, m.count a := Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = _ := pad.symm.trans (Multiset.toFinset_sum_count_eq m)

/-- Two finite interior triple points exhaust the projective ramification.
Every fibre then meets the chart and the already checked covered-cubic
operator obstruction applies to the original pair for every rational twist. -/
theorem two_interior_triples_exclude {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h))
    (s t : K) (sn : s ≠ 0) (tn : t ≠ 0) (different : s ≠ t) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    max v.num.natDegree v.denom.natDegree=3 →
    fibreIndex N D s=3 → fibreIndex N D t=3 → False := by
  classical
  intro v ι N D deg st tt
  have degree : max N.natDegree D.natDegree=3 := by
    simpa only [N,D,natDegree_map_eq_of_injective ι.injective] using deg
  have dn : D ≠ 0 := (Polynomial.map_ne_zero_iff ι.injective).mpr v.denom_ne_zero
  have cop : IsCoprime N D := v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)
  have nc (b : K) : N-C b*D ≠ 0 := by
    intro z
    have id := sub_eq_zero.mp z
    have cd := natDegree_eq_zero_of_isUnit (cop.symm.isUnit_of_dvd ⟨C b,id.trans (mul_comm _ _)⟩)
    have le := natDegree_C_mul_le b D
    rw [← id,cd] at le
    omega
  have red (a : K) (d : D.eval a=0) : N.eval a ≠ 0 := by
    intro n
    obtain ⟨f,g,id⟩ := cop
    have val := congrArg (eval a) id
    simp [n,d] at val
  let m := (branchPolynomial N D).roots
  have counts (a : K) : m.count a=fibreIndex N D a-1 :=
    (count_roots _).trans (local_branch_index N D a dn nc red)
  have lower := sum_count_bound m {0,s,t}
  simp [sn,sn.symm,tn,tn.symm,different,different.symm,counts,st,tt] at lower
  have total := cubic_branch_total N D dn nc degree
  change m.card+(infinityIndex N D-1)=4 at total
  have cover := simple_marks_cover N D dn nc red degree (by omega) (by omega)
  have finite (b : K) : ∃ a : K, a ≠ 0 ∧ D.eval a ≠ 0 ∧ N.eval a / D.eval a=b := by
    obtain ⟨a,aa,val⟩ := cover (some b)
    by_cases da : D.eval a=0
    · simp [fibreValue,da] at val
    · exact ⟨a,aa,da,by simpa [fibreValue,da] using val⟩
  obtain ⟨a,aa,val⟩ := cover none
  have pole : D.eval a=0 := by by_contra h; simp [fibreValue,h] at val
  have marks := covered_cubic_requires_two_double_marks hr u h hn P Q unit p q deg finite ⟨a,aa,pole⟩
  change fibreIndex N D 0=2 ∧ _ at marks
  omega

#print axioms simple_marks_cover
#print axioms two_interior_triples_exclude
end
end CubicDescentAssembly

-- DescentCyclicAssembly.lean SHA256 0b9a5dbb94c3fdcf5778df3b48ea31fd1f3906a35654d3176f7353302b84c6bd

namespace CubicDescentAssembly
open Polynomial CubicRamification
open CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm

/-- The index of the projective source point, including infinity. -/
def sourceIndex {K : Type*} [Field K] [CharZero K] (N D : Polynomial K) : Option K → ℕ
  | none => infinityIndex N D
  | some a => fibreIndex N D a

/-- Genuine marked-cube membership requires equality of regenerated
division fields, not just membership of the two operators in the proposed field. -/
theorem marked_triple_excludes {K : Type*} [Field K] [CharZero K]
    (ι : BaseLine →+* K) (u : positionField) (V : Ambient)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (z : K) (zn : z ≠ 0) :
    let v := positionLineEquiv u
    let N := v.num.map ι
    let D := v.denom.map ι
    max v.num.natDegree v.denom.natDegree=3 →
    fibreIndex N D z=3 → (infinityIndex N D=3 ∨ fibreIndex N D 0=3) →
    generatedOverParameter u V ≠ generatedOverParameter (embedChart P) (embedChart Q) := by
  intro v N D deg triple mark eqn
  have inc : targetPositions u ≤ generatedOverParameter (embedChart P) (embedChart Q) := by
    rw [← eqn]
    apply Subfield.closure_mono
    rintro _ (rfl|rfl) <;> simp
  rcases mark with inf|zero
  · obtain ⟨s,sn,_,mem⟩ := original_infinity_triple_cube ι u deg inf z zn triple
    apply (scaled_cube_excluded s⁻¹ (inv_ne_zero sn) P Q unit).1
    simpa only [map_inv₀,div_eq_mul_inv] using inc mem
  · obtain ⟨s,sn,_,mem⟩ := original_zero_triple_cube ι u deg zero z zn triple
    exact (scaled_cube_excluded s sn P Q unit).2 (inc mem)

/-- The cyclic ramification profile is excluded for the actual embedded
cubic position, every rational scalar momentum twist and arbitrary finite
orders of the two proposed regular generators. -/
theorem cyclic_cubic_no_regeneration {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {r : K} (hr : Transcendental ℚ r) (u h : positionField)
    (nonconstant : positionDerivative u ≠ 0) (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (a b : Option K) (different : a ≠ b) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    max v.num.natDegree v.denom.natDegree=3 →
    sourceIndex N D a=3 → sourceIndex N D b=3 →
    generatedOverParameter u (twistedMomentum u h) ≠
      generatedOverParameter (embedChart P) (embedChart Q) := by
  intro v ι N D deg ia ib eqn
  have mixed (z : K) (iz : fibreIndex N D z=3) (inf : infinityIndex N D=3) : False := by
    by_cases zz : z=0
    · subst z
      have x0 := finite_index_base_change ι v.num v.denom 0
      rw [map_zero] at x0
      have xi := infinity_index_base_change ι v.num v.denom
      exact both_omitted_triples_no_regeneration u _ P Q unit deg (x0.symm.trans iz) (xi.symm.trans inf) eqn
    · exact marked_triple_excludes ι u _ P Q unit z zz deg iz (Or.inl inf) eqn
  cases a with
  | none =>
    cases b with
    | none => exact different rfl
    | some t => exact mixed t ib ia
  | some s =>
    cases b with
    | none => exact mixed s ia ib
    | some t =>
      have diff : s ≠ t := fun e => different (congrArg some e)
      by_cases s0 : s=0
      · subst s
        exact marked_triple_excludes ι u _ P Q unit t diff.symm deg ib (Or.inr ia) eqn
      by_cases t0 : t=0
      · subst t
        exact marked_triple_excludes ι u _ P Q unit s diff deg ia (Or.inr ib) eqn
      have pin : embedChart P ∈ generatedOverParameter u (twistedMomentum u h) := by
        rw [eqn]
        apply Subfield.subset_closure
        simp
      have qin : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h) := by
        rw [eqn]
        apply Subfield.subset_closure
        simp
      exact two_interior_triples_exclude hr u h nonconstant P Q unit pin qin s t s0 t0 diff deg ia ib

#print axioms marked_triple_excludes
#print axioms cyclic_cubic_no_regeneration
end
end CubicDescentAssembly
