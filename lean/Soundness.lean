import Relations
import Mathlib.Tactic

namespace RankTwo

variable {A : Type*} [Ring A]

def NF.value (w : Key → A) : NF → A
  | .empty => 0
  | .node l k c r => l.value w + c • w k + r.value w

theorem bump_value (o : NF) (k : Key) (c : Int) (w : Key → A) :
    (bump o k c).value w = o.value w + c • w k := by
  induction o with
  | empty => by_cases hc : c = 0 <;> simp [bump, hc, NF.value]
  | node l a v r hl hr =>
    by_cases hc : c = 0
    · simp [bump, hc]
    by_cases hk : k = a
    · subst k
      simp only [bump, if_neg hc, if_true, if_pos rfl, NF.value, add_zsmul]
      abel
    · by_cases h : branchIndex k < branchIndex a <;> simp [bump, hc, hk, h, NF.value, hl, hr] <;> abel

theorem fold_value (f : NF → Key → Int → NF) (w v : Key → A)
    (step : ∀ o k c, (f o k c).value w = o.value w + c • v k) (t o : NF) :
    (t.foldl f o).value w = o.value w + t.value v := by
  induction t generalizing o with
  | empty => simp [NF.foldl, NF.value]
  | node l k c r il ir =>
    by_cases h : c = 0
    · simp [NF.foldl, h, NF.value, il, ir, add_assoc]
    · simp [NF.foldl, h, NF.value, il, ir, step, add_assoc]

theorem value_scale (w : Key → A) (a : Int) (t : NF) :
    t.value (fun k => a • w k) = a • t.value w := by
  induction t with
  | empty => simp [NF.value]
  | node l k c r hl hr => simp only [NF.value, hl, hr, smul_add, smul_comm c a]

theorem value_left (w : Key → A) (a : A) (t : NF) :
    t.value (fun k => a * w k) = a * t.value w := by
  induction t with
  | empty => simp [NF.value]
  | node l k c r hl hr => simp only [NF.value, hl, hr, mul_add, mul_smul_comm]

theorem addScaled_value (w : Key → A) (a : Int) (v o : NF) :
    (addScaled a v o).value w = o.value w + a • v.value w := by
  unfold addScaled
  rw [fold_value _ _ (fun k => a • w k), value_scale]
  intro acc k c
  rw [bump_value, smul_smul, mul_comm]

theorem empty_value (v : NF) (h : v.isEmpty = true) (w : Key → A) : v.value w = 0 := by
  induction v with
  | empty => rfl
  | node l k c r hl hr =>
    simp [NF.isEmpty] at h
    simp [NF.value, h.1.1, hl h.1.2, hr h.2]

structure Frame (A : Type*) [Ring A] where
  x : A
  q : A
  p : A
  z : A
  xq : Commute x q
  pz : Commute p z
  pq : Commute p q
  zx : Commute z x
  px : p*x = x*p+1
  zq : z*q = q*z+1

def word (s : Frame A) (k : Key) : A := s.x^k.1 * s.q^k.2.1 * s.p^k.2.2.1 * s.z^k.2.2.2

theorem coeff_word (s : Frame A) (i j : Nat) (key : Key) :
    word s (key.1+i,key.2.1+j,key.2.2.1,key.2.2.2) =
    (s.x^i*s.q^j)*word s key := by
  rcases key with ⟨u,w,k,l⟩
  have h := ((s.xq.pow_left u).pow_right j).symm.eq
  simp only [word, Nat.add_comm u i, Nat.add_comm w j, pow_add]
  calc
    _ = s.x^i*(s.x^u*s.q^j)*s.q^w*s.p^k*s.z^l := by noncomm_ring
    _ = _ := by rw [← h]; noncomm_ring

def coeffValue (s : Frame A) (ts : Terms) : A :=
  (ts.map fun (i,j,c) => c • (s.x^i*s.q^j)).sum

theorem coeff_value (s : Frame A) (ts : Terms) (v o : NF) :
    (coeffMul ts v o).value (word s) = o.value (word s) + coeffValue s ts * v.value (word s) := by
  induction ts generalizing o with
  | nil => simp [coeffMul, coeffValue]
  | cons head tail ih =>
    rcases head with ⟨i,j,c⟩
    unfold coeffMul
    rw [List.foldl_cons]
    change (coeffMul tail v _).value _ = _
    rw [ih]
    rw [fold_value _ _ (fun k => (c • (s.x^i*s.q^j))*word s k)]
    · rw [value_left]
      simp [coeffValue, add_mul, add_assoc]
    · rintro acc ⟨u,w,k,l⟩ a
      rw [bump_value, coeff_word s i j (u,w,k,l)]
      simp only [smul_mul_assoc, smul_smul, mul_comm c a]

theorem d_pow (d x : A) (hd : d*x=x*d+1) (n : Nat) :
    d*x^n = x^n*d + n • x^(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simpa using hd
    | succ n =>
      calc
        d*x^(n+1+1) = (x^(n+1)*d+(n+1) • x^n)*x := by
          rw [pow_succ x (n+1), ← mul_assoc, ih]; rfl
        _ = x^(n+1)*(x*d+1)+(n+1) • (x^n*x) := by
          rw [add_mul, mul_assoc, hd, smul_mul_assoc]
        _ = _ := by
          rw [← pow_succ x n, mul_add, mul_one, ← mul_assoc, ← pow_succ]
          simp only [Nat.add_sub_cancel, succ_nsmul]
          abel

theorem p_word (s : Frame A) (i j k l : Nat) :
    s.p*word s (i,j,k,l) =
    word s (i,j,k+1,l) + (i:Int) • word s (i-1,j,k,l) := by
  simp only [word, ← mul_assoc, d_pow _ _ s.px, add_mul, smul_mul_assoc]
  have h := (s.pq.pow_right j).eq
  simp only [mul_assoc, h, pow_succ', natCast_zsmul]

theorem z_word (s : Frame A) (i j k l : Nat) :
    s.z*word s (i,j,k,l) =
    word s (i,j,k,l+1) + (j:Int) • word s (i,j-1,k,l) := by
  have h₁ := (s.zx.pow_right i).eq
  have h₂ := (s.pz.symm.pow_right k).eq
  calc
    _ = s.x^i*(s.z*s.q^j)*s.p^k*s.z^l := by
      simp only [word, ← mul_assoc, h₁]
    _ = _ := by
      rw [d_pow _ _ s.zq, mul_add, add_mul, add_mul]
      simp only [word, pow_succ', natCast_zsmul, mul_smul_comm, smul_mul_assoc]
      congr 1
      calc
        _ = (s.x^i*s.q^j)*(s.z*s.p^k)*s.z^l := by noncomm_ring
        _ = _ := by rw [h₂]; noncomm_ring

def momVal (s : Frame A) (isX : Bool) := if isX then s.p else s.z

theorem momentum_value (s : Frame A) (b : Bool) (v : NF) :
    (momentum b v).value (word s) = momVal s b * v.value (word s) := by
  unfold momentum
  rw [fold_value _ _ (fun k => momVal s b * word s k), value_left]
  · simp [NF.value, EmptyCollection.emptyCollection]
  · rintro o ⟨i,j,k,l⟩ a
    cases b <;>
      simp only [Bool.false_eq_true, if_false, if_true, bump_value, momVal,
        z_word, p_word, smul_add, smul_smul, add_assoc]

def betaVal (s : Frame A) :=
  coeffValue s [(2,0,3)] * s.p + coeffValue s [(0,0,2),(1,1,-6)] * s.z +
  coeffValue s [(0,2,-9)]
def twiceD0Val (s : Frame A) :=
  coeffValue s [(0,0,1),(1,1,3)] * s.p + coeffValue s [(0,2,-6)] * s.z

theorem beta_value (s : Frame A) (v : NF) :
    (beta v).value (word s) = betaVal s * v.value (word s) := by
  simp only [beta, betaVal, coeff_value, momentum_value, momVal, if_true, Bool.false_eq_true,
    if_false, NF.value, add_mul, mul_assoc]
  change 0 + _ + _ + _ = _
  abel

theorem twiceD0_value (s : Frame A) (v : NF) :
    (twiceD0 v).value (word s) = twiceD0Val s * v.value (word s) := by
  simp only [twiceD0, twiceD0Val, coeff_value, momentum_value, momVal, if_true,
    Bool.false_eq_true, if_false, NF.value, add_mul, mul_assoc]
  change 0 + _ + _ = _
  abel

def operatorValue (s : Frame A) : List Terms → A
  | [] => 0
  | c::cs => coeffValue s c + operatorValue s cs * betaVal s

theorem operator_value (s : Frame A) (cs : List Terms) (v o : NF) :
    (betaPoly cs v o).value (word s) = o.value (word s) + operatorValue s cs * v.value (word s) := by
  induction cs generalizing v o with
  | nil => simp [betaPoly, operatorValue]
  | cons c cs ih =>
    cases cs with
    | nil => simp [betaPoly, operatorValue, coeff_value]
    | cons d ds =>
      rw [betaPoly, ih, coeff_value, beta_value, operatorValue]
      simp only [operatorValue, add_mul, mul_assoc, add_assoc]

theorem one_value (s : Frame A) : oneNF.value (word s) = 1 := by
  rw [oneNF, bump_value]
  simp [NF.value, word, EmptyCollection.emptyCollection]

def rVal (s : Frame A) := coeffValue s [(1,0,2),(2,1,-3)]
def sVal (s : Frame A) := operatorValue s opS
def tVal (s : Frame A) := operatorValue s opT
def dVal (s : Frame A) := operatorValue s opL + (denL / 2) • twiceD0Val s

theorem r_ok (s : Frame A) (v : NF) : (R v).value (word s) = rVal s * v.value (word s) := by
  change (coeffMul _ _ _).value _ = _
  rw [coeff_value]; exact zero_add _
theorem s_ok (s : Frame A) (v : NF) : (S v).value (word s) = sVal s * v.value (word s) := by
  rw [S, operator_value]; exact zero_add _
theorem t_ok (s : Frame A) (v : NF) : (T v).value (word s) = tVal s * v.value (word s) := by
  rw [T, operator_value]; exact zero_add _
theorem d_ok (s : Frame A) (v : NF) : (D v).value (word s) = dVal s * v.value (word s) := by
  rw [D, addScaled_value, operator_value, twiceD0_value, dVal, add_mul, smul_mul_assoc]
  change 0 + _ + _ = _
  rw [zero_add]

theorem check_sound (s : Frame A) (a b : NF → NF) (u v : A) (n : Int)
    (ha : ∀ t, (a t).value (word s) = u*t.value (word s))
    (hb : ∀ t, (b t).value (word s) = v*t.value (word s))
    (h : checkComm a b n = true) : u*v-v*u=(n:A) := by
  unfold checkComm at h
  have hh := empty_value _ h (word s)
  simp only [addScaled_value, ha, hb, one_value, mul_one, neg_smul, one_smul, zsmul_one] at hh
  abel_nf at hh ⊢
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; abel_nf; abel_nf at hh; exact hh)

end RankTwo
