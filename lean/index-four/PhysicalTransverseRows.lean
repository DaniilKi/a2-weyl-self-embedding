import RankTwo

/-! Polynomial transverse commutators and the physical momentum recovery
identities, before taking inverses in the Weyl division ring. -/
namespace RankTwoAudit.TransverseRows
open RankTwo RankTwo.LaurentChart
noncomputable section

def E0 : W := EulerW-(9:ℂ) • (Yw*Kw)
abbrev Hp := Hw+posX*Rw*Rw
def c11 : W := (3:ℂ) • (posX*posX)
def c12 : W := (2:ℂ) • 1 - (6:ℂ) • (posX*posQ)
def c21 : W := (-4:ℂ) • (Rw*Rw*Rw*posX)
def c22 : W := (4:ℂ) • (Rw*Rw*Rw*posQ) - (3:ℂ) • (Rw*Rw*Yw*Yw)
def vec : W := c11*momP+c12*momZ
def physE : W := EulerW - (9:ℂ) • (Yw*bW) + (15:ℂ) • integralW

theorem chart_E0 (f : V) (i k : ℤ) : chart E0 f i k = 5*((i:ℂ)-3)*f (i-3) k := by
  simp only [E0,map_sub,map_smul,map_mul,LinearMap.sub_apply,LinearMap.smul_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Module.End.mul_apply,chart_Euler,chart_y,chart_K,
    LaurentFibre.K,mon,LinearMap.coe_mk,AddHom.coe_mk,sub_zero,sub_add_cancel]
  push_cast
  ring_nf

local macro "chart_identity" : tactic => `(tactic|
  (apply faithful
   apply LinearMap.ext
   intro f
   funext i k
   simp only [Hp,map_sub,map_add,map_smul,map_mul,map_one,Module.End.mul_apply,Module.End.one_apply,
     LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,Pi.sub_apply,Pi.add_apply,
     Pi.smul_apply,smul_eq_mul,chart_E0,chart_H,chart_K,chart_Zw,chart_x,chart_y,chart_r,
     LaurentFibre.H,LaurentFibre.K,LaurentFibre.Z,X,mon,LinearMap.coe_mk,AddHom.coe_mk,
     Int.cast_add,Int.cast_sub,Int.cast_ofNat]
   ring_nf))

theorem e0_H : E0*Hw-Hw*E0 = (15:ℂ) • (Rw*Rw*Rw*Hw) := by chart_identity
theorem e0_Hp : E0*Hp-Hp*E0 = (15:ℂ) • (Rw*Rw*Rw*Hp) := by chart_identity
theorem e0_Z : E0*Zw-Zw*E0 = (30:ℂ) • (Rw*Rw*Rw*Zw+posX*Rw*Rw) := by chart_identity
theorem r_H : Rw*Hw=Hw*Rw := by chart_identity
theorem r_Hp : Rw*Hp=Hp*Rw := by chart_identity
theorem r_Z : Rw*Zw=Zw*Rw := by chart_identity
theorem r_Y : Rw*Yw=Yw*Rw := by chart_identity
theorem r_x : Rw*posX=posX*Rw := by chart_identity
theorem y_x : Yw*posX=Rw := by chart_identity
theorem conjugate : Yw*Hp=Hw*Yw := by chart_identity

theorem E0_from_image :
    E0 = (5:ℂ) • (Rw*Rw*Rw*Rw*newP) + Zw + (4:ℂ) • (Rw*Rw*Rw*newZ*newQ)
      - (144:ℂ) • (Rw*newQ) - (4:ℂ) • (Rw*Rw*Rw) - (9:ℂ) • (Yw*Kw) := by
  rw [OreTable.transverseNumerator]
  unfold numeratorD E0
  abel

/-- The whole transverse term belongs to the image. Its internal ordering
therefore works for both scalar actions. -/
def imagePart : W := (5:ℂ) • (Rw*Rw*Rw*Rw*newP) + (4:ℂ) • (Rw*Rw*Rw*newZ*newQ)
      - (144:ℂ) • (Rw*newQ) - (4:ℂ) • (Rw*Rw*Rw)

theorem E0_split : E0 = imagePart + (Zw - (9:ℂ) • (Yw*Kw)) := by
  rw [E0_from_image]
  unfold imagePart
  abel

private theorem vec_from_beta : vec = betaW+(9:ℂ) • (posQ*posQ) := by
  apply faithful
  apply LinearMap.ext
  intro f
  funext i k
  simp only [vec,c11,c12,betaW,map_mul,map_add,map_sub,map_smul,map_one,chart_x,chart_q,chart_y,
    Module.End.mul_apply,Module.End.one_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,X,Q,mon,
    LinearMap.coe_mk,AddHom.coe_mk]
  ring_nf

theorem vec_from_K : Rw*Rw*vec = (3:ℂ) • (bW-Kw) := by
  rw [vec_from_beta]
  apply faithful
  apply LinearMap.ext
  intro f
  funext i k
  simp only [bW,map_mul,map_add,map_sub,map_smul,map_one,chart_r,chart_q,chart_y,chart_K,chart_beta,
    Module.End.mul_apply,Module.End.one_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,
    Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,LaurentFibre.K,gaugedDy,potential,dy,Q,mon,
    LinearMap.coe_mk,AddHom.coe_mk,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  ring_nf

private theorem physE_linear : physE = c21*momP+c22*momZ := by
  unfold physE EulerW c21 c22
  simp only [mul_add,sub_mul,smul_mul_assoc,mul_smul_comm,mul_assoc]
  abel

local macro "adjugate" : tactic => `(tactic|
  (rw [physE_linear]
   apply faithful
   apply LinearMap.ext
   intro f
   funext i k
   simp only [vec,c11,c12,c21,c22,map_mul,map_add,map_sub,map_smul,map_one,chart_x,chart_q,
     chart_r,chart_y,Module.End.mul_apply,Module.End.one_apply,LinearMap.sub_apply,
     LinearMap.smul_apply,LinearMap.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.add_apply,
     smul_eq_mul,X,Q,mon,LinearMap.coe_mk,AddHom.coe_mk]
   ring_nf))

theorem recover_p :
    c22*vec - c12*physE = (-5:ℂ) • (Rw*Rw*Rw*Rw*momP) := by adjugate
theorem recover_z :
    c11*physE - c21*vec = (-5:ℂ) • (Rw*Rw*Rw*Rw*momZ) := by adjugate

#print axioms e0_H
#print axioms e0_Hp
#print axioms e0_Z
#print axioms E0_from_image
#print axioms vec_from_K
#print axioms recover_p
#print axioms recover_z
end
end RankTwoAudit.TransverseRows
