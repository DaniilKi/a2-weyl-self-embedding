import RankTwo

/-! Polynomial multiplication identities for the right table on 1,Z,H,HZ.
Proofs use the injective, already defined Laurent chart. -/
namespace RankTwo.LaurentChart
noncomputable section
private abbrev U := Hw*Zw
private abbrev A := numeratorA
private abbrev B := numeratorB
private abbrev a := Rw*Rw*Rw
private abbrev Hp := Hw + posX*Rw*Rw
private abbrev Up := Zw*Hp

local macro "rows" : tactic => `(tactic|
  (apply faithful
   apply LinearMap.ext
   intro f
   funext i k
   simp only [Up,Hp,U,a,A,B,map_mul,map_add,map_sub,map_smul,map_one,
     Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.smul_apply,
     LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply,chart_y,chart_r,chart_x,X,chart_H,
     chart_Zw,chart_A,chart_B,mon,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
     LaurentFibre.A,LaurentFibre.B,LaurentFibre.K,LaurentFibre.H,LaurentFibre.Z,
     Int.cast_add,Int.cast_sub,Int.cast_ofNat]
   ring_nf))

set_option maxHeartbeats 2000000

theorem longitudinal_y : (216:ℂ) • Yw = B - Zw*A - (12:ℂ) • U := by rows
theorem longitudinal_yZ : (72:ℂ) • (Yw*Zw) = A*A - Zw*B - (12:ℂ) • (Hw*A) - (288:ℂ) • 1 := by rows
theorem longitudinal_HU : Hw*U = Zw + Yw*A - (24:ℂ) • (Yw*Hw) - (12:ℂ) • a := by rows
theorem longitudinal_yH : (72:ℂ) • (Yw*Hw) = (12:ℂ) • (Yw*A) - Hw*B + U*A + (12:ℂ) • Zw + (72:ℂ) • a := by rows
theorem longitudinal_comm : Hw*Yw - Yw*Hw = a := by rows
theorem opposite_y : (216:ℂ) • Yw = B - A*Zw - (12:ℂ) • Up := by rows
theorem opposite_yZ : (72:ℂ) • (Zw*Yw) = A*A - B*Zw - (12:ℂ) • (A*Hp) - (288:ℂ) • 1 := by rows
theorem opposite_HU : Up*Hp = Zw + A*Yw - (24:ℂ) • (Hp*Yw) + (12:ℂ) • a := by rows
theorem opposite_yH : (72:ℂ) • (Hp*Yw) = (12:ℂ) • (A*Yw) - B*Hp + A*Up + (12:ℂ) • Zw - (72:ℂ) • a := by rows

/-- Last columns after the H and yH rows have been evaluated. The coefficient
a=r³ commutes with Z in the longitudinal ring. -/
theorem longitudinal_yU : (72:ℂ) • (Yw*U) = (Hw*A)*A - U*B -
    (12:ℂ) • ((1+Yw*Zw)*A) - (288:ℂ) • Hw - (72:ℂ) • (Zw*a) := by rows
theorem opposite_Uy : (72:ℂ) • (Up*Yw) = A*(A*Hp) - B*Up -
    (12:ℂ) • (A*(1+Zw*Yw)) - (288:ℂ) • Hp + (72:ℂ) • (a*Zw) := by rows
theorem opposite_square : Hp*Hp = 1+Zw*Yw := by rows

#print axioms longitudinal_y
#print axioms longitudinal_yZ
#print axioms longitudinal_HU
#print axioms longitudinal_yH
#print axioms longitudinal_comm
#print axioms opposite_y
#print axioms opposite_yZ
#print axioms opposite_HU
#print axioms opposite_yH
#print axioms longitudinal_yU
#print axioms opposite_Uy
#print axioms opposite_square
end
end RankTwo.LaurentChart
