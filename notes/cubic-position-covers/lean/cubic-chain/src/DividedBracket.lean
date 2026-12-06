import AlgebraicAnalysis.Ore.RightDivision
import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

namespace BirationalBridge
open AlgebraicAnalysis.OreDivision
noncomputable section

/-- Generator calculation for the divided commutator on the Frobenius centre.
It holds for every Weyl pair in every ring killed by p squared, also for p=2.
The displayed sign corresponds to [d,x]=1. -/
theorem bracket_powers_mod_square {A : Type*} [Ring A] (p : ℕ) [Fact p.Prime]
    (square : (p : A)^2 = 0) (d x : A) (unit : d*x-x*d=1) :
    x^p*d^p - d^p*x^p = (p : A) := by
  have hp := (Fact.out : p.Prime)
  have cancel (a : ℕ) (ha : p*p ∣ a) : (a : A)=0 := by
    obtain ⟨m,rfl⟩ := ha
    rw [Nat.cast_mul,Nat.cast_mul,← pow_two,square,zero_mul]
  have mid (i : ℕ) (ipos : i ≠ 0) (ilt : i<p) :
      ((p.choose i * p.descFactorial i : ℕ) : A)=0 := by
    apply cancel
    apply Nat.mul_dvd_mul (hp.dvd_choose_self ipos ilt)
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero ipos
    rw [hr,hs,Nat.succ_descFactorial_succ]
    exact dvd_mul_right _ _
  have wilson : p ∣ (p-1).factorial+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    simp only [Nat.cast_add,Nat.cast_one,ZMod.wilsons_lemma,neg_add_cancel])
  have fac : (p.factorial : A) + p = 0 := by
    have e : p.factorial + p = p*((p-1).factorial+1) := by
      conv_lhs => lhs; rw [← Nat.succ_pred_eq_of_pos hp.pos, Nat.factorial_succ]
      rw [show p.pred+1=p from Nat.succ_pred_eq_of_pos hp.pos, Nat.pred_eq_sub_one]
      simp [Nat.mul_add]
    rw [← Nat.cast_add,e]
    exact cancel _ (Nat.mul_dvd_mul_left p wilson)
  have expand := OreAmbient.commutator_pow_mul_pow d x unit p p
  rw [Finset.sum_range_succ] at expand
  have onlyZero : (∑ i ∈ Finset.range p, if i≤p then (p.choose i*p.descFactorial i) •
      (x^(p-i)*d^(p-i)) else 0) = x^p*d^p := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b hb hn
      have lt := Finset.mem_range.mp hb
      simp [lt.le,nsmul_eq_mul,mid b hn lt]
    · simp [hp.pos]
  rw [onlyZero] at expand
  simp only [le_refl,ite_true,Nat.choose_self,one_mul,Nat.descFactorial_self,
    Nat.sub_self,pow_zero,mul_one,nsmul_eq_mul] at expand
  have hf : (p.factorial : A) = -(p : A) := eq_neg_of_add_eq_zero_left fac
  rw [expand,hf]
  abel

end
end BirationalBridge

#print axioms BirationalBridge.bracket_powers_mod_square
