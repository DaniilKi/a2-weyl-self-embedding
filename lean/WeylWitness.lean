import Soundness
import Obstruction

namespace RankTwo

open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Universal
noncomputable section

def source : Frame W where
  x := posX
  q := posQ
  p := momP
  z := momZ
  xq := sub_eq_zero.mp (by rw [canonical_br]; norm_num [Matrix.J, Matrix.one_apply])
  pz := sub_eq_zero.mp (by rw [canonical_br]; norm_num [Matrix.J, Matrix.one_apply])
  pq := sub_eq_zero.mp (by rw [canonical_br]; norm_num [Matrix.J, Matrix.one_apply])
  zx := zx_rel
  px := by simpa [add_comm] using sub_eq_iff_eq_add.mp xp_rel
  zq := by simpa [add_comm] using sub_eq_iff_eq_add.mp zq_rel

def newR : W := rVal source
def newQ : W := (denT : ℂ)⁻¹ • tVal source
def newP : W := (denL : ℂ)⁻¹ • dVal source
def newZ : W := (denS : ℂ)⁻¹ • sVal source

end
end RankTwo
