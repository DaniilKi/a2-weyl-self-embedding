import Soundness

namespace RankTwo

variable {A : Type*} [Ring A]

private theorem commuteCoeff (s : Frame A) (a : A) (hx : Commute a s.x)
    (hq : Commute a s.q) (ts : Terms) : Commute a (coeffValue s ts) := by
  induction ts with
  | nil => exact Commute.zero_right _
  | cons t ts ih =>
    obtain ⟨i,j,c⟩ := t
    exact (((hx.pow_right i).mul_right (hq.pow_right j)).smul_right c).add_right ih

private theorem commuteBetaR (s : Frame A) : Commute (betaVal s) (rVal s) := by
  apply sub_eq_zero.mp
  simpa only [Int.cast_zero] using check_sound s beta R _ _ 0 (beta_value s) (r_ok s) (by decide +kernel)

theorem commuteOperatorR (s : Frame A) (cs : List Terms) :
    Commute (rVal s) (operatorValue s cs) := by
  have hx : Commute (rVal s) s.x := (commuteCoeff s s.x (Commute.refl _) s.xq _).symm
  have hq : Commute (rVal s) s.q := (commuteCoeff s s.q s.xq.symm (Commute.refl _) _).symm
  induction cs with
  | nil => exact Commute.zero_right _
  | cons c cs ih =>
    exact (commuteCoeff s _ hx hq c).add_right (ih.mul_right (commuteBetaR s).symm)

theorem transverseBracket (s : Frame A) :
    dVal s * rVal s - rVal s * dVal s = (denL : A) := by
  have h := check_sound s twiceD0 R _ _ 2 (twiceD0_value s) (r_ok s) (by decide +kernel)
  have hc := (commuteOperatorR s opL).symm.eq
  rw [dVal, add_mul, mul_add, hc, smul_mul_assoc, mul_smul_comm]
  rw [add_sub_add_left_eq_sub, ← smul_sub, h]
  change (denL / 2) • ((2 : Int) : A) = _
  rw [zsmul_eq_mul, ← Int.cast_mul]
  rfl

end RankTwo

