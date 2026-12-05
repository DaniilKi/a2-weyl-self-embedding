import Mathlib.Tactic

namespace RankTwo.LaurentFibre

-- f i k is the coefficient of r^i y^k. All stencils use finite shifts.
abbrev Coeffs (F : Type*) := ℤ → ℤ → F
variable {F : Type*} [Field F] [CharZero F]

def shift (j : ℤ) (f : Coeffs F) (i k : ℤ) := f (i-j) k

-- H = r^3 (d/dy - 1/(2y)), K = r^3 d/dy, Z = (H^2-1)/y.
def H (f : Coeffs F) (i k : ℤ) := ((k : F)+1/2) * f (i-3) (k+1)
def K (f : Coeffs F) (i k : ℤ) := ((k : F)+1) * f (i-3) (k+1)
def Z (f : Coeffs F) (i k : ℤ) :=
  ((k : F)+3/2)*((k : F)+5/2)*f (i-6) (k+3) - f i (k+1)
def A (f : Coeffs F) (i k : ℤ) := Z (Z f) i k + 24*K f i k
def B (f : Coeffs F) (i k : ℤ) := Z (A f) i k + 12*H (Z f) i k + 216*f i (k-1)
def S (f : Coeffs F) (i k : ℤ) := (A f (i+2) k - 24*f (i+2) k)
def T (f : Coeffs F) (i k : ℤ) := B f (i+1) k / 5184
def N (f : Coeffs F) (i k : ℤ) := (5*(i : F)+9*(k : F))*f i k - Z f (i+3) k

set_option maxHeartbeats 4000000
local macro "coefficients" : tactic => `(tactic|
  (simp only [S,T,N,A,B,Z,K,H,shift,Int.cast_add,Int.cast_sub,Int.cast_ofNat]
   <;> ring_nf))

theorem fibreBracket (f : Coeffs F) (i k : ℤ) :
    S (T f) i k - T (S f) i k = f i k := by coefficients

theorem eulerS (f : Coeffs F) (i k : ℤ) :
    N (S f) i k - S (N f) i k = -4*S f i k + 144*f (i+2) k := by coefficients

theorem eulerT (f : Coeffs F) (i k : ℤ) :
    N (T f) i k - T (N f) i k = 4*T f i k := by coefficients

-- The common linear combination in the gauge-normalized transverse operator.
def combine (g h j f : Coeffs F) (i k : ℤ) : F :=
  (g (i+1) k - 4*h (i+1) k + 144*j (i+3) k + 4*f (i+1) k)/5

def D (f : Coeffs F) := combine (N f) (S (T f)) (T f) f

private theorem passS (g h j f : Coeffs F) (i k : ℤ) :
    S (combine g h j f) i k = combine (S g) (S h) (S j) (S f) i k := by
  unfold combine
  coefficients

private theorem passT (g h j f : Coeffs F) (i k : ℤ) :
    T (combine g h j f) i k = combine (T g) (T h) (T j) (T f) i k := by
  unfold combine
  coefficients

private theorem subS (g h : Coeffs F) (i k : ℤ) :
    S (fun u v => g u v - h u v) i k = S g i k - S h i k := by coefficients

theorem transverseS (f : Coeffs F) (i k : ℤ) :
    D (S f) i k - S (D f) i k = 0 := by
  have ts : T (S f) = fun u v => S (T f) u v - f u v := by
    funext u v
    linear_combination -fibreBracket f u v
  unfold D
  rw [passS]
  unfold combine
  rw [ts, subS]
  have he := eulerS f (i+1) k
  rw [show i+1+2 = i+3 by omega] at he
  dsimp only
  linear_combination he / 5

theorem transverseT (f : Coeffs F) (i k : ℤ) :
    D (T f) i k - T (D f) i k = 0 := by
  unfold D
  rw [passT]
  unfold combine
  linear_combination (eulerT f (i+1) k - 4 * fibreBracket (T f) (i+1) k) / 5

theorem zFormula (f : Coeffs F) (i k : ℤ) :
    Z f i k = H (H f) i (k+1) - f i (k+1) := by coefficients

theorem bFormula (f : Coeffs F) (i k : ℤ) :
    B f i k = Z (Z (Z f)) i k + 18*(Z (K f) i k + K (Z f) i k)
      - 6*H f (i-6) (k+3) + 6*f (i-9) (k+4) + 216*f i (k-1) := by coefficients

theorem sShift (j : ℤ) (f : Coeffs F) : S (shift j f) = shift j (S f) := by
  funext i k
  coefficients

theorem tShift (j : ℤ) (f : Coeffs F) : T (shift j f) = shift j (T f) := by
  funext i k
  coefficients

theorem transverseR (f : Coeffs F) (i k : ℤ) :
    D (shift 1 f) i k - shift 1 (D f) i k = f i k := by
  unfold D
  rw [tShift, sShift]
  simp only [combine, shift, N, Z, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
  ring_nf

#print axioms transverseR
#print axioms transverseS
#print axioms transverseT
#print axioms fibreBracket
#print axioms eulerS
#print axioms eulerT
end RankTwo.LaurentFibre
