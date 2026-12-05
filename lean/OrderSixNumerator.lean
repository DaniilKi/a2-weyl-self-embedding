import OrderFourNumerator

namespace RankTwo.OreTable
open MvPolynomial LaurentChart
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

theorem rep_A_table (f : Poly) :
    rep numeratorA f = r*(r*(rep newZ f)) + (24:Poly)*f := by
  have h := congrArg (fun w : W => rep w f) orderFourNumerator
  simp only [map_mul,map_sub,map_smul,map_one,Module.End.mul_apply,Module.End.one_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,rep_R,← C_mul'] at h
  rw [show (C (24:ℂ) : Poly) = 24 from map_ofNat _ _] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem delta_int (c : ℤ) : delta (c : Poly) = 0 := by simp [delta]

theorem beta_zero : beta 0 = 0 := by simp [beta,delta]
theorem orderSixNumerator : (5184 : ℂ) • (Rw*newQ) = numeratorB := by
  apply faithful
  apply LinearMap.ext
  intro f
  simp only [numeratorB,map_smul,map_add,map_mul,Module.End.mul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,rep_R,rep_Z,rep_H,rep_Y,rep_A_table]
  simp only [newQ,newZ,map_smul,LinearMap.smul_apply,tVal,sVal,opT,opS,table_cons,← C_mul']
  simp only [operatorValue,map_zero,LinearMap.zero_apply,beta_zero,beta_add,beta_mul]
  unfold z0 z1 z2 j0 j1 h0 h1 h r y
  simp only [cp,cS0,cS1,cS2,cS3,cS4,cT0,cT1,cT2,cT3,cT4,cT5,cT6,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [delta_add,delta_sub,delta_neg,delta_mul,delta_pow,delta_C,delta_int,delta_num,
    delta_nat,delta_one,delta_zero,delta_x,delta_q,zero_mul,mul_zero,zero_add,add_zero,
    Nat.reduceSub,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,pow_zero,pow_one]
  apply MvPolynomial.funext
  intro v
  simp only [map_add,map_sub,map_mul,map_pow,map_intCast,map_natCast,map_ofNat,map_one,map_zero,
    map_neg,eval_C,denS,denT,Int.cast_ofNat,Int.cast_neg]
  ring

theorem originalCanonicalPair : newZ*newQ - newQ*newZ = 1 :=
  LaurentChart.scalar_of_numerators newZ newQ orderFourNumerator orderSixNumerator

#print axioms originalCanonicalPair
#print axioms orderSixNumerator
end
end RankTwo.OreTable
