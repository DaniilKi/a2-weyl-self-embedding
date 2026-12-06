import DescentOperatorsBatch
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Pochhammer

namespace CubicDescentAssembly
open CubicScaledOre CubicRamification Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem rational_derivative_add (f g : RatFunc K) : targetRationalDerivative (f+g)=targetRationalDerivative f+targetRationalDerivative g := by
  apply (finiteScalar (0 : K) 0).injective
  rw [map_add,← finite_scalar_derivative,← finite_scalar_derivative,← finite_scalar_derivative,map_add]
  noncomm_ring

private theorem rational_derivative_mul (f g : RatFunc K) : targetRationalDerivative (f*g)=targetRationalDerivative f*g+f*targetRationalDerivative g := by
  apply (finiteScalar (0 : K) 0).injective
  rw [← finite_scalar_derivative,map_add,map_mul,map_mul,map_mul,← finite_scalar_derivative,← finite_scalar_derivative]
  noncomm_ring

private theorem rational_derivative_constant (c : K) : targetRationalDerivative (RatFunc.C c)=0 := by
  simp [targetRationalDerivative,targetPolynomial]

theorem rational_derivative_variable : targetRationalDerivative (RatFunc.X : RatFunc K)=1 := by
  simp [targetRationalDerivative,targetPolynomial]

def rationalDerivation : Derivation K (RatFunc K) (RatFunc K) where
  toFun := targetRationalDerivative
  map_add' := rational_derivative_add
  map_smul' c x := by
    simp only [RingHom.id_apply,RatFunc.smul_eq_C_mul]
    rw [rational_derivative_mul,rational_derivative_constant,zero_mul,zero_add]
  map_one_eq_zero' := by simpa using rational_derivative_constant (1 : K)
  leibniz' a b := by change targetRationalDerivative (a*b)=_; rw [rational_derivative_mul]; simp [smul_eq_mul]; ring

def rationalMultiplication : RatFunc K →+* Module.End K (RatFunc K) where
  toFun := LinearMap.mulLeft K
  map_one' := by ext f : 1; exact one_mul _
  map_zero' := by ext f : 1; exact zero_mul _
  map_mul' a b := by ext f : 1; exact mul_assoc _ _ _
  map_add' a b := by ext f : 1; exact add_mul _ _ _

theorem rational_action_commutes (f : RatFunc K) :
    rationalDerivation.toLinearMap*rationalMultiplication f-rationalMultiplication f*rationalDerivation.toLinearMap=
      rationalMultiplication (targetRationalDerivative f) := by
  ext g : 1
  change targetRationalDerivative (f*g)-f*targetRationalDerivative g=targetRationalDerivative f*g
  rw [rational_derivative_mul,add_sub_cancel_right]

def rationalMonomial (n : ℤ) (c : K) : RatFunc K := RatFunc.C c*(RatFunc.X : RatFunc K)^n

theorem derivative_rational_monomial (n : ℤ) (c : K) :
    rationalDerivation (rationalMonomial n c)=rationalMonomial (n-1) (c*(n : K)) := by
  change targetRationalDerivative (RatFunc.C c*RatFunc.X^n)=_
  rw [rational_derivative_mul,rational_derivative_constant,zero_mul,zero_add]
  have h := rationalDerivation.leibniz_zpow (RatFunc.X : RatFunc K) n
  change targetRationalDerivative (RatFunc.X^n)=n • (RatFunc.X^(n-1) • targetRationalDerivative RatFunc.X) at h
  rw [h,rational_derivative_variable,smul_eq_mul,mul_one,zsmul_eq_mul,rationalMonomial,map_mul,map_intCast,mul_assoc]

def eulerRaise (twist : K) : Module.End K (RatFunc K) :=
  -(rationalMultiplication (RatFunc.X : RatFunc K))^2*rationalDerivation.toLinearMap+
    rationalMultiplication (RatFunc.C twist)*rationalMultiplication RatFunc.X

theorem eulerRaise_monomial (twist : K) (n : ℤ) (c : K) :
    eulerRaise twist (rationalMonomial n c)=rationalMonomial (n+1) (c*(twist-(n : K))) := by
  change -(RatFunc.X*(RatFunc.X*rationalDerivation (rationalMonomial n c)))+
    RatFunc.C twist*(RatFunc.X*rationalMonomial n c)=_
  rw [derivative_rational_monomial]
  have nz : (RatFunc.X : RatFunc K)≠0 := RatFunc.X_ne_zero
  rw [rationalMonomial,rationalMonomial,rationalMonomial,zpow_sub₀ nz,zpow_add₀ nz,zpow_one]
  simp only [map_mul,map_sub,map_intCast]
  field_simp [nz]; ring

theorem derivative_power_monomial (j : ℕ) (n : ℤ) (c : K) :
    (rationalDerivation.toLinearMap^j) (rationalMonomial n c)=
      rationalMonomial (n-(j : ℤ)) (c*(descPochhammer K j).eval (n : K)) := by
  induction j with
  | zero => simp [rationalMonomial]
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,ih,show rationalDerivation.toLinearMap _ = rationalDerivation _ from rfl,
      derivative_rational_monomial,descPochhammer_succ_eval]
    push_cast
    congr 1 <;> ring

theorem raise_power_monomial (twist : K) (j : ℕ) (n : ℤ) (c : K) :
    (eulerRaise twist^j) (rationalMonomial n c)=
      rationalMonomial (n+(j : ℤ)) (c*(descPochhammer K j).eval (twist-(n : K))) := by
  induction j with
  | zero => simp [rationalMonomial]
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,ih,eulerRaise_monomial,descPochhammer_succ_eval]
    push_cast
    congr 1 <;> ring

/-- Distinct Laurent exponents stay distinct in the rational target field. -/
def laurentToRational : LaurentPolynomial K →+* RatFunc K :=
  LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

theorem laurentToRational_injective : Function.Injective (laurentToRational (K := K)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro l zero
  obtain ⟨n,p,eqn⟩ := l.exists_T_pow
  have H := congrArg (laurentToRational (K := K)) eqn
  rw [map_mul,zero,zero_mul] at H
  change LaurentPolynomial.eval₂ RatFunc.C _ (Polynomial.toLaurent p)=0 at H
  rw [LaurentPolynomial.eval₂_toLaurent] at H
  have alg : Polynomial.eval₂RingHom (RatFunc.C : K →+* RatFunc K) RatFunc.X=targetPolynomial := by
    apply Polynomial.ringHom_ext <;> simp [targetPolynomial]
  change (Polynomial.eval₂RingHom RatFunc.C RatFunc.X) p=0 at H
  rw [alg] at H
  have pz := (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mp H
  rw [pz,map_zero] at eqn
  have cancel := congrArg (fun f : LaurentPolynomial K => f*LaurentPolynomial.T (-(n : ℤ))) eqn
  change 0 * _ = (l * LaurentPolynomial.T n) * LaurentPolynomial.T (-(n : ℤ)) at cancel
  rw [zero_mul,mul_assoc,← LaurentPolynomial.T_add,add_neg_cancel,LaurentPolynomial.T_zero,mul_one] at cancel
  exact cancel.symm

#print axioms rational_action_commutes
#print axioms derivative_rational_monomial
#print axioms derivative_power_monomial
#print axioms raise_power_monomial
#print axioms laurentToRational_injective
end
end CubicDescentAssembly
