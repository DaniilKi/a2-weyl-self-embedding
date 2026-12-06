import CubicGenericDerivative

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis DifferentialOperators PolynomialOperators MvPolynomial
noncomputable section

def embedDifferential : DiffOp ℚ 2 →+* Ambient :=
  embedWeyl.comp (weylEquiv ℚ 2).symm.toRingHom

def chartScalar : A →+* Ambient := embedChart.comp coefficient.toRingHom
def chartPartial (i : Fin 2) : Ambient := embedDifferential (derivationElem (pderiv i))

theorem partial_scalar (i : Fin 2) (a : A) :
    chartPartial i * chartScalar a - chartScalar a * chartPartial i = chartScalar (pderiv i a) := by
  change embedDifferential _ * embedDifferential (multiplicationAlgHom ℚ A a) -
    embedDifferential (multiplicationAlgHom ℚ A a) * embedDifferential _ =
    embedDifferential (multiplicationAlgHom ℚ A _)
  rw [← map_mul,← map_mul,← map_sub]
  apply congrArg embedDifferential
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  change pderiv i (a*b)-a*pderiv i b = pderiv i a*b
  rw [Derivation.leibniz]; simp [smul_eq_mul,mul_comm]

def xSpeed : A := -x^2
def qSpeed : A := C (-(2/3 : ℚ))+2*x*q
def transverseFactor : A := -(3*x^2)

theorem generic_in_partials :
    genericDerivative = chartScalar xSpeed * chartPartial 0 + chartScalar qSpeed * chartPartial 1 := by
  change embedDifferential _ = embedDifferential (multiplicationAlgHom ℚ A xSpeed) * embedDifferential _ +
    embedDifferential (multiplicationAlgHom ℚ A qSpeed) * embedDifferential _
  rw [← map_mul,← map_mul,← map_add]
  apply congrArg embedDifferential
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  change (-(1/3 : ℚ)) • tangent b = xSpeed * pderiv 0 b + qSpeed * pderiv 1 b
  simp only [tangent,xSpeed,qSpeed,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,Algebra.smul_def]
  rw [MvPolynomial.algebraMap_eq]
  have h3 : (C (1/3 : ℚ) : A)*3 = 1 := by
    rw [← map_ofNat (C : ℚ →+* A) 3,← map_mul]; norm_num
  have h2 : (C (2/3 : ℚ) : A) = 2*C (1/3 : ℚ) := by
    rw [← map_ofNat (C : ℚ →+* A) 2,← map_mul]; norm_num
  rw [map_neg,map_neg,h2]
  linear_combination (-x^2*pderiv 0 b+2*x*q*pderiv 1 b)*h3

theorem scalar_ne {a : A} (ha : a ≠ 0) : chartScalar a ≠ 0 := by
  intro eqn
  have e := embedChart_injective (eqn.trans embedChart.map_zero.symm)
  have := congrArg (fun T : longitudinal => T.val 1) e
  exact ha (by simpa using (show a*1=0 from this))

theorem transverse_factor_ne : chartScalar transverseFactor ≠ 0 :=
  scalar_ne (by simp [transverseFactor,x])

def transverse : Ambient := (chartScalar transverseFactor)⁻¹ * chartPartial 1

theorem transverse_scaled : chartScalar transverseFactor * transverse = chartPartial 1 := by
  simp [transverse,transverse_factor_ne]

theorem transverse_scalar (a : A) : transverse * chartScalar a - chartScalar a * transverse =
    (chartScalar transverseFactor)⁻¹ * chartScalar (pderiv 1 a) := by
  have h := ((Commute.all a transverseFactor).map chartScalar).inv_right₀.eq
  unfold transverse
  rw [← mul_assoc (chartScalar a),h,mul_assoc,mul_assoc,← mul_sub,partial_scalar]

private theorem partial_two : (pderiv (1 : Fin 2)) (2 : A) = 0 := (pderiv _).map_natCast 2
private theorem partial_three : (pderiv (1 : Fin 2)) (3 : A) = 0 := (pderiv _).map_natCast 3

theorem transverse_parameter : transverse * chartScalar (x*y)-chartScalar (x*y)*transverse = 1 := by
  rw [transverse_scalar,show pderiv 1 (x*y) = transverseFactor by
    simp [x,y,q,transverseFactor,Derivation.leibniz,pderiv_X,smul_eq_mul,partial_two,partial_three]; ring,
    inv_mul_cancel₀ transverse_factor_ne]

private theorem partials_commute (i j : Fin 2) : Commute (chartPartial i) (chartPartial j) := by
  apply Commute.map _ embedDifferential
  apply Subtype.ext
  exact pderiv_mul_pderiv_comm i j

private theorem bracket_product (a b c : Ambient) :
    a*(b*c)-(b*c)*a = (a*b-b*a)*c + b*(a*c-c*a) := by noncomm_ring

theorem transverse_generic : Commute transverse genericDerivative := by
  let b := chartScalar transverseFactor
  let qd := chartPartial 1
  let g := genericDerivative
  have hbr : qd*g-g*qd = chartScalar (2*x)*qd := by
    change chartPartial 1*genericDerivative-genericDerivative*chartPartial 1 = _
    rw [generic_in_partials,mul_add,add_mul,show ∀ a b c d : Ambient, a+b-(c+d) = (a-c)+(b-d) by intros; abel]
    rw [bracket_product,bracket_product,partial_scalar,partial_scalar,(partials_commute 1 0).eq]
    simp [xSpeed,qSpeed,x,q,pderiv_X,Derivation.leibniz,smul_eq_mul,qd,partial_two]
  have hb : g*b-b*g = -(chartScalar (2*x)*b) := by
    change positionDerivative (embedChart (coefficient transverseFactor)) = _
    rw [derivative_on_chart,← map_mul,← map_neg]
    apply congrArg chartScalar
    have ht3 : tangent (3 : A) = 0 := tangent.map_natCast 3
    have hd : tangent transverseFactor = -(18*x^3) := by
      rw [transverseFactor,map_neg,Derivation.leibniz,ht3,Derivation.leibniz_pow,tangent_x]
      simp [smul_eq_mul,two_nsmul]; ring
    rw [hd,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_neg]
    unfold transverseFactor
    have h3 : (C (1/3 : ℚ) : A)*3 = 1 := by
      rw [← map_ofNat (C : ℚ →+* A) 3,← map_mul]; norm_num
    linear_combination (6*x^3)*h3
  have hscale : b*transverse = qd := transverse_scaled
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ transverse_factor_ne
  change b*(transverse*g-g*transverse) = b*0
  calc
    _ = (b*transverse)*g-g*(b*transverse)+(g*b-b*g)*transverse := by noncomm_ring
    _ = _ := by rw [hscale,hbr,hb,neg_mul,mul_assoc,hscale]; simp
end
end CubicComponentBalance.Chart





