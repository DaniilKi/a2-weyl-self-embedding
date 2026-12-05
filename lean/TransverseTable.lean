import OrderSixNumerator

namespace RankTwo.OreTable
open MvPolynomial LaurentChart
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

def b0 := 1-C (129/8 : ℂ)*y^2+C (27/2 : ℂ)*y^3-C (99/32 : ℂ)*y^4
def bInt := y-C (43/8 : ℂ)*y^3+C (27/8 : ℂ)*y^4-C (99/160 : ℂ)*y^5
def mu := -C (4/3 : ℂ)*x^2*y^3-C (5/6 : ℂ)*x^2*y^4*(1+3*x*q)
def e0 := 9*y*b0-15*bInt+9*q^2*mu

theorem rep_D0 (f : Poly) : rep (twiceD0Val source) f =
    (1+3*x*q)*pderiv 0 f-6*q^2*pderiv 1 f := by
  simp only [twiceD0Val,map_add,map_mul,LinearMap.add_apply,Module.End.mul_apply,coefficient]
  rw [show source.p = momP from rfl,show source.z = momZ from rfl,rep_p,rep_z]
  change cp _ * pderiv 0 f + cp _ * pderiv 1 f = _
  norm_num [cp]; ring

theorem eulerRemainder (f : Poly) : rep EulerW f =
    C (5/2 : ℂ)*r^4*rep (twiceD0Val source) f + e0*f+mu*beta f := by
  simp only [EulerW,bW,integralW,map_mul,map_add,map_sub,map_smul,map_one,rep_R,rep_Y,
    rep_x,rep_q,rep_p,rep_z,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,← C_mul',mulOp,LinearMap.coe_mk,AddHom.coe_mk,rep_D0]
  unfold e0 mu b0 bInt beta delta r y
  change _ = _ + _ + _ * (3*x^2*pderiv 0 f + (2-6*x*q)*pderiv 1 f - 9*q^2*f)
  apply MvPolynomial.funext; intro v
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,map_neg,eval_C,px,pq,
    Derivation.coeFn_coe]
  ring

def tRow (j : Nat) := cp (opT[j]?.getD [])
def sRow (j : Nat) := cp (opS[j]?.getD [])
def lRow (j : Nat) := cp (opL[j]?.getD [])

-- Coefficients of beta^k composed with the integer numerator of T.
def derivativeRow : Nat → Nat → Poly
  | 0, j => tRow j
  | k+1, 0 => delta (derivativeRow k 0)
  | k+1, j+1 => delta (derivativeRow k (j+1)) + derivativeRow k j

def productRow (j : Nat) := C ((denS:ℂ)⁻¹*(denT:ℂ)⁻¹) *
    (sRow 0*derivativeRow 0 j+sRow 1*derivativeRow 1 j+sRow 2*derivativeRow 2 j+
     sRow 3*derivativeRow 3 j+sRow 4*derivativeRow 4 j)

def lowRow : Nat → Poly
  | 0 => e0-z0+4*r^3
  | 1 => mu-z1
  | 2 => -z2
  | _ => 0

def RowIdentity (j : Nat) : Prop :=
  5*r^4*C ((denL:ℂ)⁻¹)*lRow j =
    lowRow j-4*r^3*productRow j+144*r*C ((denT:ℂ)⁻¹)*tRow j

end
end RankTwo.OreTable
