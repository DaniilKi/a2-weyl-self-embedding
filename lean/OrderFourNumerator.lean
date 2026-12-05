import OreTable
import LaurentChart
import Mathlib.Algebra.MvPolynomial.Funext

namespace RankTwo.OreTable
open MvPolynomial LaurentChart
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem rep_Y (f : Poly) : rep Yw f = y*f := by
  simp only [Yw,map_sub,map_smul,map_one,map_mul,rep_x,rep_q,Module.End.mul_apply,
    Module.End.one_apply,LinearMap.smul_apply,LinearMap.sub_apply]
  change (2 : ℂ) • f - (3 : ℂ) • (x*(q*f)) = _
  simp only [← C_mul',y]
  apply MvPolynomial.funext; intro v
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,eval_C]
  ring

theorem rep_R (f : Poly) : rep Rw f = r*f := by
  simp only [Rw,map_mul,rep_x,Module.End.mul_apply,rep_Y]
  change x*(y*f)=_; unfold r; ring

theorem rep_Beta (f : Poly) : rep betaW f = beta f := by
  simp only [betaW,map_sub,map_smul,map_one,map_mul,rep_x,rep_q,rep_p,rep_z,
    LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,rep_Y,Module.End.one_apply]
  change (3 : ℂ) • (x*(x*pderiv 0 f)) - (2 : ℂ) • (pderiv 1 f - y*pderiv 1 f)
    - (9 : ℂ) • (q*(q*f)) = _
  simp only [← C_mul',y,beta,delta]
  apply MvPolynomial.funext; intro v
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,eval_C]
  ring

def h := 1 - C (419/24 : ℂ)*y^2 + C (89/6 : ℂ)*y^3 - C (329/96 : ℂ)*y^4
def h0 := h - C (1/2 : ℂ)*x*r^2
def h1 := - C (1/3 : ℂ)*r^2
def j0 := - C (419/24 : ℂ) + C (89/6 : ℂ)*y - C (329/96 : ℂ)*y^2 - C (1/2 : ℂ)*x^3
def j1 := - C (1/3 : ℂ)*x^2

local macro "poly_action" : tactic => `(tactic|
  (simp only [map_add,map_sub,map_smul,map_mul,map_one,rep_x,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,Module.End.mul_apply,Module.End.one_apply,rep_Y,rep_R,rep_Beta,
    mulOp,LinearMap.coe_mk,AddHom.coe_mk,← C_mul',neg_div,map_neg]
   ring))

theorem rep_H (f : Poly) : rep Hw f = h0*f+h1*beta f := by
  unfold Hw hW h0 h1 h; poly_action

theorem rep_J (f : Poly) : rep Jw f = j0*f+j1*beta f := by
  unfold Jw j0 j1; poly_action

theorem rep_K (f : Poly) : rep Kw f = h*f+h1*beta f := by
  simp only [Kw,map_add,map_smul,map_mul,rep_x,Module.End.mul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,rep_R,rep_H,← C_mul',h0]
  change _ + _ + _ * (x*(r*(r*f))) = _
  ring

def z0 := y*(j0*(h0+1)+j1*delta h0)
def z1 := y*(j0*h1+j1*(h0+1+delta h1))
def z2 := y*j1*h1
theorem rep_Z (f : Poly) : rep Zw f = z0*f+z1*beta f+z2*beta (beta f) := by
  simp only [Zw,map_add,map_one,map_mul,Module.End.mul_apply,LinearMap.add_apply,
    Module.End.one_apply,rep_Y,rep_J,rep_H,beta_add,beta_mul,z0,z1,z2]
  ring

theorem delta_add (a b : Poly) : delta (a+b) = delta a+delta b := by
  simp only [delta,map_add]; ring
theorem delta_sub (a b : Poly) : delta (a-b) = delta a-delta b := by
  simp only [delta,map_sub]; ring
theorem delta_neg (a : Poly) : delta (-a) = -delta a := by
  simp only [delta,map_neg]; ring
theorem delta_mul (a b : Poly) : delta (a*b) = delta a*b+a*delta b := by
  simp only [delta,pderiv_mul]; ring
theorem delta_pow (a : Poly) (n : ℕ) : delta (a^n) = n*a^(n-1)*delta a := by
  simp only [delta,pderiv_pow]; ring
theorem delta_C (c : ℂ) : delta (C c) = 0 := by simp [delta,pderiv_C]
theorem delta_nat (n : ℕ) : delta (n : Poly) = 0 := by simp [delta]
theorem delta_one : delta 1 = 0 := by simpa only [Nat.cast_one] using delta_nat 1
theorem delta_zero : delta 0 = 0 := by simpa only [Nat.cast_zero] using delta_nat 0
theorem delta_num (n : ℕ) [n.AtLeastTwo] : delta (ofNat(n) : Poly) = 0 := delta_nat n
theorem delta_x : delta x = 3*x^2 := by norm_num [delta,x,q,pderiv_X]
theorem delta_q : delta q = 2-6*x*q := by norm_num [delta,x,q,pderiv_X]

theorem orderFourNumerator :
    Rw*Rw*newZ = numeratorA - (24 : ℂ) • 1 := by
  apply faithful
  apply LinearMap.ext
  intro f
  simp only [newZ,numeratorA,map_sub,map_smul,map_mul,map_add,map_one,Module.End.mul_apply,
    Module.End.one_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,
    rep_R,rep_Z,rep_K,sVal,opS,table_cons,
    beta_add,beta_mul,← C_mul']
  simp only [operatorValue,map_zero,LinearMap.zero_apply]
  unfold z0 z1 z2 j0 j1 h0 h1 h r y
  simp only [delta_add,delta_sub,delta_neg,delta_mul,delta_pow,delta_C,delta_nat,delta_num,delta_one,delta_zero,
    delta_x,delta_q,zero_mul,mul_zero,zero_add,add_zero,
    Nat.reduceSub, Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,pow_zero,pow_one]
  apply MvPolynomial.funext
  intro v
  simp only [cp,cS0,cS1,cS2,cS3,cS4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    map_add,map_sub,map_mul,map_pow,map_intCast,map_natCast,map_ofNat,map_one,map_zero,
    map_neg,eval_C,denS,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast]
  ring

#print axioms orderFourNumerator
end
end RankTwo.OreTable
