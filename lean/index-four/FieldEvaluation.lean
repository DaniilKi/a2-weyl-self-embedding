import GradedLeading
import ChartStencil
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Field specialization of the principal Laurent polynomial on each
homogeneous longitudinal layer. -/
namespace RankTwoAudit.FieldEvaluation
open RankTwo.Fractions ChartStencil
noncomputable section
open scoped Classical
local instance : Field CoefficientField := RatFunc.instField ℂ
local instance : Field ParameterField := RatFunc.instField CoefficientField
local instance : Field SymbolField := RatFunc.instField ParameterField

private theorem evalLaurent_injective {A E : Type*} [CommRing A] [Field E]
    (f : A →+* E) (x : Eˣ) (hi : Function.Injective (Polynomial.eval₂RingHom f (x : E))) :
    Function.Injective (LaurentPolynomial.eval₂ f x) := by
  intro u v eq
  obtain ⟨n,p,hp⟩ := LaurentPolynomial.exists_T_pow (u-v)
  have ev := congrArg (LaurentPolynomial.eval₂ f x) hp
  rw [LaurentPolynomial.eval₂_toLaurent,map_mul,map_sub,eq,sub_self,zero_mul] at ev
  have zp : p = 0 := hi (ev.trans (Polynomial.eval₂RingHom f (x : E)).map_zero.symm)
  have z := hp
  rw [zp,map_zero] at z
  apply sub_eq_zero.mp
  rw [←IsUnit.mul_left_inj (LaurentPolynomial.isUnit_T (R := A) (n : ℤ)),zero_mul]
  exact z.symm

abbrev r := (RatFunc.X : CoefficientField)
abbrev p := (RatFunc.X : ParameterField)
abbrev v := (RatFunc.X : SymbolField)
abbrev theta := 24*v^2/(RatFunc.C p-v^2)
private theorem denominator_ne : RatFunc.C p - v^2 ≠ 0 := by
  have q : (Polynomial.C p - Polynomial.X^2 : Polynomial ParameterField) ≠ 0 := by
    intro h
    have bad := congrArg (fun f : Polynomial ParameterField => f.coeff 2) h
    simp at bad
  simpa only [map_sub,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X] using RatFunc.algebraMap_ne_zero q
theorem theta_ne : theta ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 RatFunc.X_ne_zero)) denominator_ne
abbrev eta := v/theta
theorem eta_ne : eta ≠ 0 := div_ne_zero RatFunc.X_ne_zero theta_ne
theorem coord_h : eta^2*theta = (RatFunc.C p-v^2)/24 := by
  unfold eta theta
  field_simp [denominator_ne,RatFunc.X_ne_zero]
theorem coord_y : eta^3*theta = (eta^2*theta)^2/v := by
  unfold eta
  field_simp [theta_ne,RatFunc.X_ne_zero]
private def rUnit := Units.mk0 r RatFunc.X_ne_zero
private def thetaUnit := Units.mk0 theta theta_ne
abbrev LP := LaurentPolynomial ℂ
abbrev LP2 := LaurentPolynomial LP
def evalR : LP →+* CoefficientField := LaurentPolynomial.eval₂ RatFunc.C rUnit
theorem evalR_injective : Function.Injective evalR :=
  evalLaurent_injective _ _ (transcendental_iff_injective.mp RatFunc.transcendental_X)
def rInParameter : LP →+* ParameterField := RatFunc.C.comp evalR
def evalTheta : LP2 →+* SymbolField :=
  LaurentPolynomial.eval₂ (RatFunc.C.comp rInParameter) thetaUnit
theorem evalTheta_injective : Function.Injective evalTheta := by
  apply evalLaurent_injective
  have scale := GradedLeading.tiedLayer_injective p RatFunc.X_ne_zero
  have coeff : Function.Injective rInParameter := RatFunc.C_injective.comp evalR_injective
  intro u v h
  apply Polynomial.map_injective _ coeff
  apply scale
  simpa only [Polynomial.aeval_def,Polynomial.eval₂_map,Polynomial.coe_eval₂RingHom,
    RatFunc.algebraMap_eq_C,thetaUnit,Units.val_mk0] using h

abbrev L2 := AddMonoidAlgebra ℂ (ℤ × ℤ)
abbrev L3 := AddMonoidAlgebra ℂ Exponents
def evalPair : L2 →+* SymbolField := evalTheta.comp AddMonoidAlgebra.curryRingEquiv.toRingHom
theorem evalPair_injective : Function.Injective evalPair :=
  evalTheta_injective.comp AddMonoidAlgebra.curryRingEquiv.injective

theorem evalPair_single (l a : ℤ) (c : ℂ) :
    evalPair (AddMonoidAlgebra.single (l,a) c) =
      RatFunc.C (RatFunc.C (RatFunc.C c)) * (RatFunc.C (RatFunc.C r) : SymbolField)^a * theta^l := by
  simp [evalPair,evalTheta,rInParameter,evalR,AddMonoidAlgebra.curryRingEquiv_single,
    LaurentPolynomial.single_eq_C_mul_T,LaurentPolynomial.eval₂_T,thetaUnit,
    rUnit,map_zpow₀]

def project : Exponents →+ (ℤ × ℤ) where
  toFun u := (u.2.1+u.2.2,u.1)
  map_zero' := rfl
  map_add' a b := by simp [Prod.mk_add_mk]; omega
def wgt (u : Exponents) := 3*u.2.1+2*u.2.2
theorem project_inj_on_grade (w : ℤ) : Set.InjOn project {u | wgt u = w} := by
  rintro ⟨a,b,c⟩ hb ⟨A,B,C⟩ hk eq
  change 3*b+2*c=w at hb
  change 3*B+2*C=w at hk
  change (b+c,a)=(B+C,A) at eq
  simp only [Prod.mk.injEq] at eq ⊢
  omega

def projectRing : L3 →+* L2 := AddMonoidAlgebra.mapDomainRingHom ℂ project
theorem projected_nonzero (u : L3) (hu : u ≠ 0) (w : ℤ)
    (hom : ∀ a ∈ u.coeff.support, wgt a=w) : projectRing u ≠ 0 := by
  have hne : u.coeff.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h =>
    hu (congrArg AddMonoidAlgebra.ofCoeff (Finsupp.support_eq_empty.mp h)))
  obtain ⟨a,ha⟩ := hne
  have inj := (project_inj_on_grade w).mono (show (u.coeff.support : Set Exponents) ⊆ _ from hom)
  have eq : (projectRing u).coeff (project a) = u.coeff a := by
    change Finsupp.mapDomain project u.coeff (project a) = _
    exact Finsupp.mapDomain_apply' _ _ (Set.Subset.rfl) inj ha
  intro zero
  rw [zero] at eq
  exact Finsupp.mem_support_iff.mp ha eq.symm

private def coeffMap : ℂ →+* SymbolField := evalPair.comp AddMonoidAlgebra.singleZeroRingHom
private def character : Multiplicative Exponents →* SymbolField where
  toFun u := eta ^ (wgt u.toAdd) * evalPair (AddMonoidAlgebra.single (project u.toAdd) (1:ℂ))
  map_one' := by
    change eta ^ (0:ℤ) * evalPair 1 = 1
    simp
  map_mul' x y := by
    change eta ^ wgt (x.toAdd+y.toAdd) * evalPair (AddMonoidAlgebra.single (project (x.toAdd+y.toAdd)) 1) = _
    have hw : wgt (x.toAdd+y.toAdd) = wgt x.toAdd + wgt y.toAdd := by simp [wgt]; ring
    rw [hw,zpow_add₀ eta_ne,map_add]
    rw [show AddMonoidAlgebra.single (project x.toAdd + project y.toAdd) (1:ℂ) =
      AddMonoidAlgebra.single (project x.toAdd) 1 * AddMonoidAlgebra.single (project y.toAdd) 1 by simp,
      map_mul]
    ring

def evaluate : L3 →+* SymbolField :=
  AddMonoidAlgebra.liftNCRingHom coeffMap character fun _ _ => Commute.all ..

theorem evaluate_single (u : Exponents) (c : ℂ) :
    evaluate (AddMonoidAlgebra.single u c) =
      eta^(wgt u) * evalPair (AddMonoidAlgebra.single (project u) c) := by
  rw [evaluate,AddMonoidAlgebra.liftNCRingHom_single]
  change evalPair (AddMonoidAlgebra.single 0 c) *
      (eta^(wgt u) * evalPair (AddMonoidAlgebra.single (project u) 1)) = _
  rw [←mul_left_comm,←map_mul]
  simp

theorem evaluate_homogeneous (u : L3) (w : ℤ)
    (hom : ∀ a ∈ u.coeff.support, wgt a=w) :
    evaluate u = eta^w * evalPair (projectRing u) := by
  classical
  have decomp : ∑ a ∈ u.coeff.support, AddMonoidAlgebra.single a (u.coeff a) = u :=
    AddMonoidAlgebra.sum_coeff_single _
  conv_lhs => rw [←decomp,map_sum]
  conv_rhs => rw [←decomp,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [evaluate_single,hom a ha]
  simp [projectRing]

theorem evaluate_homogeneous_ne_zero (u : L3) (hu : u ≠ 0) (w : ℤ)
    (hom : ∀ a ∈ u.coeff.support, wgt a=w) : evaluate u ≠ 0 := by
  rw [evaluate_homogeneous u w hom]
  apply mul_ne_zero (zpow_ne_zero _ eta_ne)
  intro bad
  exact projected_nonzero u hu w hom (evalPair_injective (bad.trans evalPair.map_zero.symm))

theorem evaluate_z : evaluate (AddMonoidAlgebra.single (0,-1,2) (1:ℂ)) = v := by
  rw [evaluate_single]
  change eta^(1:ℤ) * evalPair (AddMonoidAlgebra.single (1,0) 1) = v
  have val : evalPair (AddMonoidAlgebra.single (1,0) (1:ℂ)) = theta := by
    simp [evalPair,evalTheta,AddMonoidAlgebra.curryRingEquiv_single,
      LaurentPolynomial.single_eq_C_mul_T,LaurentPolynomial.eval₂_T,thetaUnit]
  rw [val,zpow_one]
  exact div_mul_cancel₀ _ theta_ne

#print axioms evalR_injective
#print axioms evalTheta_injective
#print axioms evalPair_injective
#print axioms projected_nonzero
#print axioms evaluate_homogeneous_ne_zero
#print axioms evaluate_z
end
end RankTwoAudit.FieldEvaluation
