import WeylPowerBasis

/-! Match the owning division-ring definition to the existing polynomial
whose action in the faithful Laurent chart is known exactly. -/
namespace RankTwo.Fractions
open LaurentChart
noncomputable section

private def yw : W := 2 - 3*posX*posQ
private def rw0 : W := posX*yw
private def vw : W := 3*posX^2*momP + (2-6*posX*posQ)*momZ
private def divided (n : ℕ) (a : W) : W := (n : ℂ)⁻¹ • a
private def bw : W := 1 - divided 4 (15*yw^2) + divided 8 (9*yw^3)
    - divided 32 (99*yw^2*(yw-2)^2)
private def hw0 : W := bw - divided 3 (rw0^2*vw) - divided 2 (posX*rw0^2)

private theorem yw_eq : yw = Yw := by
  simp only [yw,Yw,Algebra.smul_def,
    show algebraMap ℂ W 2 = 2 from map_natCast _ 2,
    show algebraMap ℂ W 3 = 3 from map_natCast _ 3,mul_one,mul_assoc]

private theorem physical_H : hw0 = Hw := by
  apply LaurentChart.faithful
  apply LinearMap.ext
  intro f
  funext i k
  rw [chart_H]
  simp only [hw0,bw,divided,rw0,yw_eq,vw,map_sub,map_add,map_smul,map_pow,map_mul,
    map_one,map_ofNat,chart_y,chart_x,chart_q,chart_p,chart_z]
  simp only [X,Q,P,Z,gaugedDr,gaugedDy,primitive,potential,LaurentFibre.H,
    pow_succ,pow_zero,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,mon,dr,dy,LinearMap.coe_mk,AddHom.coe_mk,
    Int.cast_add,Int.cast_sub,Int.cast_ofNat]
  norm_num [show ∀ (n : ℕ) (g : V), (n : Op) g = n • g from fun n g => by simp,
    Pi.smul_apply,nsmul_eq_mul]
  ring_nf

private theorem divide_scalar (n : ℕ) (a : W) :
    ofWeyl (divided n a) = ofWeyl a / (n : F) := by
  let c := ofWeyl.comp (algebraMap ℂ W)
  rw [divided,Algebra.smul_def,Algebra.commutes,map_mul,div_eq_mul_inv]
  exact congrArg (ofWeyl a * ·) ((map_inv₀ c (n : ℂ)).trans (by rw [map_natCast]))

private theorem of_y_ne : ofWeyl yw ≠ 0 := by
  have := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  exact fun h => second_factor_not_scalar 0 (by simpa [yw] using ofWeyl.injective (h.trans ofWeyl.map_zero.symm))

private theorem cancel_y : ofWeyl rw0 ^ 3 * (ofWeyl yw)⁻¹ = ofWeyl posX * ofWeyl rw0^2 := by
  have xy : Commute posX yw := by
    unfold yw
    exact (Commute.ofNat_right _ _).sub_right
      (((Commute.ofNat_right _ _).mul_right (Commute.refl _)).mul_right source.xq)
  have comm : Commute (ofWeyl posX) (ofWeyl rw0) := ((Commute.refl posX).mul_right xy).map ofWeyl
  have mult : ofWeyl rw0 ^ 3 = (ofWeyl posX * ofWeyl rw0 ^ 2)*ofWeyl yw := by
    rw [(comm.pow_right 2).eq,mul_assoc,←map_mul]
    exact pow_succ _ 2
  rw [mult,mul_assoc,mul_inv_cancel₀ of_y_ne,mul_one]

theorem fibreZ_eq_polynomial : fibreZ = ofWeyl Zw := by
  have c2 : ofWeyl 2 = 2 := map_natCast _ 2
  have c3 : ofWeyl 3 = 3 := map_natCast _ 3
  have c6 : ofWeyl 6 = 6 := map_natCast _ 6
  have c9 : ofWeyl 9 = 9 := map_natCast _ 9
  have c15 : ofWeyl 15 = 15 := map_natCast _ 15
  have c99 : ofWeyl 99 = 99 := map_natCast _ 99
  have normH : ofWeyl hw0 =
      (1 - 15*ofWeyl yw^2/4 + 9*ofWeyl yw^3/8 - 99*ofWeyl yw^2*(ofWeyl yw-2)^2/32)
      - ofWeyl rw0^2*ofWeyl vw/3 - ofWeyl rw0^3*(ofWeyl yw)⁻¹/2 := by
    simp only [hw0,bw,map_sub,map_add,map_one,cancel_y,divide_scalar,map_mul,map_pow,c2,c9,c15,c99,Nat.cast_ofNat]
  have hz := congrArg ofWeyl Z_factor
  rw [map_mul,map_sub,map_mul,map_one,←yw_eq,←physical_H] at hz
  have hy : ofWeyl yw = 2-3*ofWeyl posX*ofWeyl posQ := by simp only [yw,map_sub,map_mul,c2,c3]
  have hr : ofWeyl rw0 = ofWeyl posX * ofWeyl yw := by simp [rw0]
  have hv : ofWeyl vw = 3*ofWeyl posX^2*ofWeyl momP+
      (2-6*ofWeyl posX*ofWeyl posQ)*ofWeyl momZ := by simp only [vw,map_add,map_sub,map_mul,map_pow,c2,c3,c6]
  unfold fibreZ
  dsimp only
  rw [←hy,←hr,←hv,←normH,pow_two,←hz,inv_mul_cancel_left₀ of_y_ne]

#print axioms fibreZ_eq_polynomial
end
end RankTwo.Fractions
