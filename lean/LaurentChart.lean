import Obstruction
import Soundness
import LaurentFibre


namespace RankTwo.LaurentChart
open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Universal
noncomputable section

abbrev V := LaurentFibre.Coeffs ℂ
abbrev Op := Module.End ℂ V

-- Multiplication by r^a y^b.
def mon (a b : ℤ) : Op where
  toFun f i k := f (i-a) (k-b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def dr : Op where
  toFun f i k := ((i : ℂ)+1) * f (i+1) k
  map_add' f g := by funext i k; simp [mul_add]
  map_smul' c f := by funext i k; simp; ring

def dy : Op where
  toFun f i k := ((k : ℂ)+1) * f i (k+1)
  map_add' f g := by funext i k; simp [mul_add]
  map_smul' c f := by funext i k; simp; ring

-- Subtract the derivatives of G = r^(-3) integral(b dy).
def primitive : Op := mon 0 1 - (43/8 : ℂ) • mon 0 3
    + (27/8 : ℂ) • mon 0 4 - (99/160 : ℂ) • mon 0 5
def potential : Op := 1 - (129/8 : ℂ) • mon 0 2
    + (27/2 : ℂ) • mon 0 3 - (99/32 : ℂ) • mon 0 4

def gaugedDr : Op := dr + (3 : ℂ) • (mon (-4) 0 * primitive)
def gaugedDy : Op := dy - mon (-3) 0 * potential

def X : Op := mon 1 (-1)
def Q : Op := (1/3 : ℂ) • ((2 : ℂ) • mon (-1) 1 - mon (-1) 2)
def P : Op := (2 : ℂ) • ((mon 0 1 - 1)*gaugedDr) +
    (mon (-1) 2 - (2 : ℂ) • mon (-1) 1)*gaugedDy
def Z : Op := (-3 : ℂ) • (mon 2 (-2)*gaugedDr + mon 1 (-1)*gaugedDy)

local macro "chart_step" : tactic => `(tactic|
  (apply LinearMap.ext
   intro f
   funext i k
   simp only [X,Q,P,Z,gaugedDr,gaugedDy,primitive,potential,
     Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply,
     LinearMap.sub_apply, LinearMap.smul_apply, Pi.add_apply, Pi.sub_apply,
     Pi.smul_apply, smul_eq_mul, mon, dr, dy, LinearMap.coe_mk,
     AddHom.coe_mk, Int.cast_add,Int.cast_sub,Int.cast_ofNat,Int.cast_neg]
   ring_nf))

set_option maxHeartbeats 6000000
def frame : Frame Op where
  x := X
  q := Q
  p := P
  z := Z
  xq := by change X*Q = Q*X; chart_step
  pz := by change P*Z = Z*P; chart_step
  pq := by change P*Q = Q*P; chart_step
  zx := by change Z*X = X*Z; chart_step
  px := by chart_step
  zq := by chart_step

private def generators : Fin 2 ⊕ Fin 2 → Op
  | .inl i => ![frame.x,frame.q] i
  | .inr i => ![frame.p,frame.z] i

private theorem relations (i j : Fin 2 ⊕ Fin 2) :
    ringCommutator (generators i) (generators j) =
      algebraMap ℂ Op (Matrix.J (Fin 2) ℂ i j) := by
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [generators, ringCommutator, Matrix.J, frame.xq.eq, frame.pz.eq, frame.pq.eq,
      frame.zx.eq, frame.px, frame.zq]

def chart : W →ₐ[ℂ] Op := freeWeylLift _ generators relations

theorem faithful : Function.Injective chart := by
  haveI := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  exact chart.toRingHom.injective

@[simp] theorem chart_x : chart posX = X := by
  rw [chart, freeWeylLift_generator]; rfl
@[simp] theorem chart_q : chart posQ = Q := by
  rw [chart, freeWeylLift_generator]; rfl
@[simp] theorem chart_p : chart momP = P := by
  rw [chart, freeWeylLift_generator]; rfl
@[simp] theorem chart_z : chart momZ = Z := by
  rw [chart, freeWeylLift_generator]; rfl

def Yw : W := (2 : ℂ) • 1 - (3 : ℂ) • (posX * posQ)
def Rw : W := posX * Yw
def betaW : W := (3 : ℂ) • (posX * posX * momP)
    - (2 : ℂ) • ((1 - Yw) * momZ) - (9 : ℂ) • (posQ * posQ)

@[simp] theorem chart_y : chart Yw = mon 0 1 := by
  simp only [Yw,map_sub,map_smul,map_one,map_mul,chart_x,chart_q]
  chart_step

@[simp] theorem chart_r : chart Rw = mon 1 0 := by
  simp only [Rw,map_mul,chart_x,chart_y]
  chart_step

theorem chart_beta : chart betaW =
    (-3 : ℂ) • (mon 1 0 * gaugedDy) - (9 : ℂ) • (Q * Q) := by
  simp only [betaW,map_sub,map_smul,map_one,map_mul,chart_x,chart_p,chart_q,chart_z,chart_y]
  chart_step

def hW : W := 1 - (419/24 : ℂ) • (Yw*Yw) + (89/6 : ℂ) • (Yw*Yw*Yw)
    - (329/96 : ℂ) • (Yw*Yw*Yw*Yw)
def Hw : W := hW - (1/2 : ℂ) • (posX*Rw*Rw) - (1/3 : ℂ) • (Rw*Rw*betaW)
def Kw : W := Hw + (1/2 : ℂ) • (posX*Rw*Rw)

theorem chart_H (f : V) (i k : ℤ) : chart Hw f i k = LaurentFibre.H f i k := by
  simp only [Hw,hW,map_add,map_sub,map_smul,map_one,map_mul,chart_x,chart_y,chart_r,chart_beta]
  simp only [X,Q,gaugedDy,potential,LaurentFibre.H,Module.End.mul_apply,
    Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mon,dy,LinearMap.coe_mk,AddHom.coe_mk]
  ring_nf

theorem chart_K (f : V) (i k : ℤ) : chart Kw f i k = LaurentFibre.K f i k := by
  simp only [Kw,map_add,map_smul,map_mul,chart_x,chart_r,LinearMap.add_apply,LinearMap.smul_apply,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Module.End.mul_apply,chart_H,LaurentFibre.H,LaurentFibre.K,
    X,mon,LinearMap.coe_mk,AddHom.coe_mk]
  ring_nf

-- J is the polynomial quotient (H-1)/y^2, with division on the left.
def Jw : W := (-419/24 : ℂ) • 1 + (89/6 : ℂ) • Yw - (329/96 : ℂ) • (Yw*Yw)
    - (1/2 : ℂ) • (posX*posX*posX) - (1/3 : ℂ) • (posX*posX*betaW)

theorem H_factor : Hw - 1 = Yw * Yw * Jw := by
  apply faithful
  simp only [Hw,hW,Jw,map_add,map_sub,map_smul,map_one,map_mul,chart_x,chart_y,chart_r]
  apply LinearMap.ext
  intro f
  funext i k
  simp only [X,mon,Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,
    LinearMap.sub_apply,LinearMap.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,LinearMap.coe_mk,AddHom.coe_mk]
  ring_nf

def Zw : W := Yw * Jw * (Hw+1)

theorem Z_factor : Yw * Zw = Hw * Hw - 1 := by
  calc
    Yw * Zw = (Yw * Yw * Jw) * (Hw+1) := by unfold Zw; noncomm_ring
    _ = _ := by rw [← H_factor, sub_mul, mul_add, one_mul, mul_one]; abel

theorem chart_Zw (f : V) (i k : ℤ) : chart Zw f i k = LaurentFibre.Z f i k := by
  have h := congrArg (fun v : W => chart v f i (k+1)) Z_factor
  simp only [map_mul,map_sub,map_one,chart_y,Module.End.mul_apply,Module.End.one_apply,
    LinearMap.sub_apply,Pi.sub_apply,mon,LinearMap.coe_mk,AddHom.coe_mk,
    sub_zero,add_sub_cancel_right,chart_H] at h
  rw [LaurentFibre.zFormula]
  simpa only [chart_H, LaurentFibre.H] using h

def numeratorA := Zw*Zw + (24 : ℂ) • Kw
def numeratorB := Zw*numeratorA + (12 : ℂ) • (Hw*Zw) + (216 : ℂ) • Yw

theorem chart_A (f : V) (i k : ℤ) : chart numeratorA f i k = LaurentFibre.A f i k := by
  simp only [numeratorA,map_mul,map_add,map_smul,Module.End.mul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,chart_Zw,chart_K,LaurentFibre.A,
    LaurentFibre.Z,chart_Zw]

theorem chart_B (f : V) (i k : ℤ) : chart numeratorB f i k = LaurentFibre.B f i k := by
  simp only [numeratorB,map_mul,map_add,map_smul,Module.End.mul_apply,LinearMap.add_apply,
    LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,chart_Zw,chart_H,chart_y,
    LaurentFibre.B,LaurentFibre.Z,LaurentFibre.H,chart_A,mon,LinearMap.coe_mk,AddHom.coe_mk,
    sub_zero]

theorem chart_S (s : W)
    (hs : Rw*Rw*s = numeratorA - (24 : ℂ) • 1) (f : V) (i k : ℤ) : chart s f i k = LaurentFibre.S f i k := by
    have h := congrArg (fun v : W => chart v f (i+2) k) hs
    simpa only [map_mul,map_sub,map_smul,map_one,chart_r,Module.End.mul_apply,
      Module.End.one_apply,LinearMap.sub_apply,LinearMap.smul_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,mon,LinearMap.coe_mk,AddHom.coe_mk,sub_zero,chart_A,
      show i+2-1-1=i by omega,LaurentFibre.S] using h

theorem chart_T (t : W)
    (ht : (5184 : ℂ) • (Rw*t) = numeratorB) (f : V) (i k : ℤ) : chart t f i k = LaurentFibre.T f i k := by
    have h := congrArg (fun v : W => chart v f (i+1) k) ht
    simp only [map_mul,map_smul,chart_r,Module.End.mul_apply,LinearMap.smul_apply,
      Pi.smul_apply,smul_eq_mul,mon,LinearMap.coe_mk,AddHom.coe_mk,sub_zero,
      add_sub_cancel_right,chart_B] at h
    unfold LaurentFibre.T
    linear_combination h / 5184

theorem scalar_of_numerators (s t : W)
    (hs : Rw*Rw*s = numeratorA - (24 : ℂ) • 1)
    (ht : (5184 : ℂ) • (Rw*t) = numeratorB) : s*t-t*s = 1 := by
  apply faithful
  simp only [map_sub,map_mul,map_one]
  apply LinearMap.ext
  intro f
  funext i k
  have seq (g : V) : chart s g = LaurentFibre.S g := funext fun u => funext (chart_S s hs g u)
  have teq (g : V) : chart t g = LaurentFibre.T g := funext fun u => funext (chart_T t ht g u)
  simpa only [LinearMap.sub_apply,Pi.sub_apply,Module.End.mul_apply,Module.End.one_apply,
    seq,teq] using (LaurentFibre.fibreBracket f i k)

-- Clear r^3 from the gauged Euler operator before returning to polynomial coordinates.
def bW : W := 1 - (129/8 : ℂ) • (Yw*Yw) + (27/2 : ℂ) • (Yw*Yw*Yw)
    - (99/32 : ℂ) • (Yw*Yw*Yw*Yw)
def integralW : W := Yw - (43/8 : ℂ) • (Yw*Yw*Yw) + (27/8 : ℂ) • (Yw*Yw*Yw*Yw)
    - (99/160 : ℂ) • (Yw*Yw*Yw*Yw*Yw)
def EulerW : W := Rw*Rw*Rw*((-4 : ℂ) • (posX*momP) + (4 : ℂ) • (posQ*momZ))
    - (3 : ℂ) • (Rw*Rw*Yw*Yw*momZ) + (9 : ℂ) • (Yw*bW) - (15 : ℂ) • integralW

theorem chart_Euler (f : V) (i k : ℤ) :
    chart EulerW f i k = (5*((i : ℂ)-3)+9*(k : ℂ))*f (i-3) k := by
  simp only [EulerW,bW,integralW,map_add,map_sub,map_smul,map_one,map_mul,
    chart_r,chart_y,chart_p,chart_z,chart_q,chart_x]
  simp only [X,Q,P,Z,gaugedDr,gaugedDy,primitive,potential,
    Module.End.mul_apply,Module.End.one_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    mon,dr,dy,LinearMap.coe_mk,AddHom.coe_mk,Int.cast_add,Int.cast_sub,
    Int.cast_ofNat,Int.cast_neg]
  ring_nf

def numeratorD (s t : W) : W := EulerW - Zw - (4 : ℂ) • (Rw*Rw*Rw*s*t)
    + (144 : ℂ) • (Rw*t) + (4 : ℂ) • (Rw*Rw*Rw)

theorem chart_D (s t d : W)
    (hs : Rw*Rw*s = numeratorA - (24 : ℂ) • 1)
    (ht : (5184 : ℂ) • (Rw*t) = numeratorB)
    (hd : (5 : ℂ) • (Rw*Rw*Rw*Rw*d) = numeratorD s t)
    (f : V) (i k : ℤ) : chart d f i k = LaurentFibre.D f i k := by
  have h := congrArg (fun v : W => chart v f (i+4) k) hd
  have se (g : V) : chart s g = LaurentFibre.S g := funext fun u => funext (chart_S s hs g u)
  have te (g : V) : chart t g = LaurentFibre.T g := funext fun u => funext (chart_T t ht g u)
  simp only [numeratorD,map_sub,map_smul,map_add,map_mul,chart_r,Module.End.mul_apply,
    LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,mon,LinearMap.coe_mk,AddHom.coe_mk,sub_zero,chart_Euler,chart_Zw,
    se,te,Int.cast_add,Int.cast_ofNat] at h
  unfold LaurentFibre.D LaurentFibre.combine LaurentFibre.N
  push_cast
  ring_nf at h ⊢
  linear_combination h / 5

theorem brackets_of_numerators (s t d : W)
    (hs : Rw*Rw*s = numeratorA - (24 : ℂ) • 1)
    (ht : (5184 : ℂ) • (Rw*t) = numeratorB)
    (hd : (5 : ℂ) • (Rw*Rw*Rw*Rw*d) = numeratorD s t) :
    s*t-t*s = 1 ∧ d*s-s*d = 0 ∧ d*t-t*d = 0 := by
  have se (g : V) : chart s g = LaurentFibre.S g := funext fun u => funext (chart_S s hs g u)
  have te (g : V) : chart t g = LaurentFibre.T g := funext fun u => funext (chart_T t ht g u)
  have de (g : V) : chart d g = LaurentFibre.D g :=
    funext fun u => funext (chart_D s t d hs ht hd g u)
  refine ⟨scalar_of_numerators s t hs ht, ?_, ?_⟩
  all_goals
    apply faithful
    simp only [map_sub,map_mul,map_zero]
    apply LinearMap.ext
    intro f
    funext i k
    simp only [LinearMap.sub_apply,Pi.sub_apply,LinearMap.zero_apply,Pi.zero_apply,
      Module.End.mul_apply,se,te,de]
  · exact LaurentFibre.transverseS f i k
  · exact LaurentFibre.transverseT f i k

#print axioms brackets_of_numerators
#print axioms chart_D
#print axioms scalar_of_numerators
#print axioms chart_H
#print axioms faithful
end
end RankTwo.LaurentChart
