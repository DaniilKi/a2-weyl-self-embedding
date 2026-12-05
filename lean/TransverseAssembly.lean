import TransverseTable

namespace RankTwo.OreTable
open MvPolynomial LaurentChart
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

private theorem cp_nil : cp [] = 0 := rfl

theorem transverseNumerator_of_rows (rows : ∀ j : Fin 11, RowIdentity j.val) :
    (5 : ℂ) • (Rw*Rw*Rw*Rw*newP) = numeratorD newZ newQ := by
  apply faithful
  apply LinearMap.ext
  intro f
  simp only [numeratorD,newP,dVal,map_mul,map_sub,map_add,map_smul,map_zsmul,
    Module.End.mul_apply,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
    rep_R,rep_Z,eulerRemainder,newQ,newZ,tVal,sVal,opS,opT,opL,table_cons,← C_mul']
  simp only [operatorValue,map_zero,LinearMap.zero_apply,beta_add,beta_mul,beta_zero]
  simp only [delta_add,delta_C,delta_zero,delta_one,zero_mul,mul_zero,zero_add,add_zero,zsmul_eq_mul]
  apply MvPolynomial.funext
  intro v
  have r00 := congrArg (eval v) (show RowIdentity 0 from rows (0 : Fin 11))
  have r01 := congrArg (eval v) (show RowIdentity 1 from rows (1 : Fin 11))
  have r02 := congrArg (eval v) (show RowIdentity 2 from rows (2 : Fin 11))
  have r03 := congrArg (eval v) (show RowIdentity 3 from rows (3 : Fin 11))
  have r04 := congrArg (eval v) (show RowIdentity 4 from rows (4 : Fin 11))
  have r05 := congrArg (eval v) (show RowIdentity 5 from rows (5 : Fin 11))
  have r06 := congrArg (eval v) (show RowIdentity 6 from rows (6 : Fin 11))
  have r07 := congrArg (eval v) (show RowIdentity 7 from rows (7 : Fin 11))
  have r08 := congrArg (eval v) (show RowIdentity 8 from rows (8 : Fin 11))
  have r09 := congrArg (eval v) (show RowIdentity 9 from rows (9 : Fin 11))
  have r10 := congrArg (eval v) (show RowIdentity 10 from rows (10 : Fin 11))
  simp only [Fin.val_ofNat, Nat.reduceMod,RowIdentity,productRow,lowRow,derivativeRow,
    sRow,tRow,lRow,opS,opT,opL,List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,
    Option.getD_some,Option.getD_none,cp_nil,delta_add,delta_zero,zero_mul,mul_zero,zero_add,add_zero] at r00 r01 r02 r03 r04 r05 r06 r07 r08 r09 r10
  norm_num only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_intCast,map_natCast,map_one,map_zero,
    map_neg,eval_C,denL,denS,denT,Int.cast_ofNat,Int.cast_neg,Int.reduceDiv] at * 
  linear_combination r00 * ((eval v) f) +
    r01 * ((eval v) (beta f)) +
    r02 * ((eval v) (beta (beta f))) +
    r03 * ((eval v) (beta (beta (beta f)))) +
    r04 * ((eval v) (beta (beta (beta (beta f))))) +
    r05 * ((eval v) (beta (beta (beta (beta (beta f)))))) +
    r06 * ((eval v) (beta (beta (beta (beta (beta (beta f))))))) +
    r07 * ((eval v) (beta (beta (beta (beta (beta (beta (beta f)))))))) +
    r08 * ((eval v) (beta (beta (beta (beta (beta (beta (beta (beta f))))))))) +
    r09 * ((eval v) (beta (beta (beta (beta (beta (beta (beta (beta (beta f)))))))))) +
    r10 * ((eval v) (beta (beta (beta (beta (beta (beta (beta (beta (beta (beta f)))))))))))

#print axioms transverseNumerator_of_rows
end
end RankTwo.OreTable
