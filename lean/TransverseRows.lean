import TransverseJets
import TransverseAssembly

namespace RankTwo.OreTable
open MvPolynomial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 32000
set_option linter.unusedSimpArgs false

local macro "verify_row" : tactic => `(tactic|
  (simp only [RowIdentity,productRow,lowRow,
     expand0_0,expand0_1,expand0_2,expand0_3,expand0_4,expand0_5,expand0_6,expand1_0,expand1_1,expand1_2,expand1_3,expand1_4,expand1_5,expand1_6,expand1_7,expand2_0,expand2_1,expand2_2,expand2_3,expand2_4,expand2_5,expand2_6,expand2_7,expand2_8,expand3_0,expand3_1,expand3_2,expand3_3,expand3_4,expand3_5,expand3_6,expand3_7,expand3_8,expand3_9,expand4_0,expand4_1,expand4_2,expand4_3,expand4_4,expand4_5,expand4_6,expand4_7,expand4_8,expand4_9,expand4_10]
   simp only [derivativeRow,sRow,tRow,lRow,opS,opT,opL,
     List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,Option.getD_some,Option.getD_none]
   simp only [jet0_0,jet0_1,jet0_2,jet0_3,jet0_4,jet0_5,jet0_6,jet1_0,jet1_1,jet1_2,jet1_3,jet1_4,jet1_5,jet1_6,jet1_7,jet2_0,jet2_1,jet2_2,jet2_3,jet2_4,jet2_5,jet2_6,jet2_7,jet2_8,jet3_0,jet3_1,jet3_2,jet3_3,jet3_4,jet3_5,jet3_6,jet3_7,jet3_8,jet3_9,jet4_0,jet4_1,jet4_2,jet4_3,jet4_4,jet4_5,jet4_6,jet4_7,jet4_8,jet4_9,jet4_10,
     cp,cS0,cS1,cS2,cS3,cS4,cT0,cT1,cT2,cT3,cT4,cT5,cT6,
     cL0,cL1,cL2,cL3,cL4,cL5,cL6,cL7,cL8,cL9,cL10,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
     e0,b0,bInt,mu,z0,z1,z2,j0,j1,h0,h1,h,r,y]
   simp only [delta_add,delta_sub,delta_neg,delta_mul,delta_pow,delta_C,delta_int,delta_nat,delta_num,
     delta_one,delta_zero,delta_x,delta_q,zero_mul,mul_zero,zero_add,add_zero,Nat.reduceSub,
     Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,pow_zero,pow_one]
   apply MvPolynomial.funext
   intro v
   simp only [map_add,map_sub,map_mul,map_pow,map_intCast,map_natCast,map_ofNat,map_one,map_zero,
     map_neg,eval_C,denS,denT,denL,Int.cast_ofNat,Int.cast_neg]
   ring))

private theorem row0 : RowIdentity 0 := by verify_row
private theorem row1 : RowIdentity 1 := by verify_row
private theorem row2 : RowIdentity 2 := by verify_row
private theorem row3 : RowIdentity 3 := by verify_row
private theorem row4 : RowIdentity 4 := by verify_row
private theorem row5 : RowIdentity 5 := by verify_row
private theorem row6 : RowIdentity 6 := by verify_row
private theorem row7 : RowIdentity 7 := by verify_row
private theorem row8 : RowIdentity 8 := by verify_row
private theorem row9 : RowIdentity 9 := by verify_row
private theorem row10 : RowIdentity 10 := by verify_row

theorem transverseNumerator :
    (5 : ℂ) • (LaurentChart.Rw*LaurentChart.Rw*LaurentChart.Rw*LaurentChart.Rw*newP) =
      LaurentChart.numeratorD newZ newQ := by
  apply transverseNumerator_of_rows
  intro j
  fin_cases j
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10

#print axioms transverseNumerator

end
end RankTwo.OreTable
