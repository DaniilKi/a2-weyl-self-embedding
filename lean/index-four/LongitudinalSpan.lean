import LongitudinalRows
import WeylPowerBasis

/-! Every column of the H and y multiplication tables on both sides. The
submodule can be the polynomial preimage of a twisted image-fraction span. -/
namespace RankTwoAudit.LongitudinalSpan
open RankTwo RankTwo.LaurentChart
open AlgebraicAnalysis.Weyl.Universal
noncomputable section
private abbrev H := Hw
private abbrev y := Yw
private abbrev Z := Zw
private abbrev U := Hw*Zw
private abbrev Hp := Hw+posX*Rw*Rw
private abbrev Up := Zw*Hp
private abbrev A := numeratorA
private abbrev B := numeratorB
private abbrev a := Rw*Rw*Rw

private theorem unscale (V : Submodule ℂ W) (n : ℂ) (hn : n ≠ 0) {x : W}
    (h : n • x ∈ V) : x ∈ V := by simpa [smul_smul,hn] using V.smul_mem n⁻¹ h

theorem right_columns (V : Submodule ℂ W) (one : (1:W) ∈ V) (z : Z ∈ V)
    (h : H ∈ V) (u : U ∈ V) (ma : ∀ x ∈ V, x*A ∈ V)
    (mb : ∀ x ∈ V, x*B ∈ V) (mc : ∀ x ∈ V, x*a ∈ V) :
    y ∈ V ∧ y*Z ∈ V ∧ y*H ∈ V ∧ y*U ∈ V ∧ H ∈ V ∧ H*Z ∈ V ∧ H*H ∈ V ∧ H*U ∈ V := by
  have va : A ∈ V := by simpa using ma _ one
  have vb : B ∈ V := by simpa using mb _ one
  have vc : a ∈ V := by simpa using mc _ one
  have vy : y ∈ V := by
    apply unscale V 216 (by norm_num)
    rw [longitudinal_y]
    exact V.sub_mem (V.sub_mem vb (ma _ z)) (V.smul_mem _ u)
  have yz : y*Z ∈ V := by
    apply unscale V 72 (by norm_num)
    rw [longitudinal_yZ]
    exact V.sub_mem (V.sub_mem (V.sub_mem (ma _ va) (mb _ z)) (V.smul_mem _ (ma _ h))) (V.smul_mem _ one)
  have yh : y*H ∈ V := by
    apply unscale V 72 (by norm_num)
    rw [longitudinal_yH]
    exact V.add_mem (V.add_mem (V.add_mem (V.sub_mem (V.smul_mem _ (ma _ vy)) (mb _ h))
      (ma _ u)) (V.smul_mem _ z)) (V.smul_mem _ vc)
  have yu : y*U ∈ V := by
    apply unscale V 72 (by norm_num)
    rw [longitudinal_yU]
    exact V.sub_mem (V.sub_mem (V.sub_mem (V.sub_mem (ma _ (ma _ h)) (mb _ u))
      (V.smul_mem _ (ma _ (V.add_mem one yz)))) (V.smul_mem _ h)) (V.smul_mem _ (mc _ z))
  have hh : H*H = 1+y*Z := by rw [Z_factor]; abel
  refine ⟨vy,yz,yh,yu,h,u,hh ▸ V.add_mem one yz,?_⟩
  rw [longitudinal_HU]
  exact V.sub_mem (V.sub_mem (V.add_mem z (ma _ vy)) (V.smul_mem _ yh)) (V.smul_mem _ vc)

theorem left_columns (V : Submodule ℂ W) (one : (1:W) ∈ V) (z : Z ∈ V)
    (h : Hp ∈ V) (u : Up ∈ V) (ma : ∀ x ∈ V, A*x ∈ V)
    (mb : ∀ x ∈ V, B*x ∈ V) (mc : ∀ x ∈ V, a*x ∈ V) :
    y ∈ V ∧ Z*y ∈ V ∧ Hp*y ∈ V ∧ Up*y ∈ V ∧ Hp ∈ V ∧ Z*Hp ∈ V ∧ Hp*Hp ∈ V ∧ Up*Hp ∈ V := by
  have va : A ∈ V := by simpa using ma _ one
  have vb : B ∈ V := by simpa using mb _ one
  have vc : a ∈ V := by simpa using mc _ one
  have vy : y ∈ V := by
    apply unscale V 216 (by norm_num)
    rw [opposite_y]
    exact V.sub_mem (V.sub_mem vb (ma _ z)) (V.smul_mem _ u)
  have zy : Z*y ∈ V := by
    apply unscale V 72 (by norm_num)
    rw [opposite_yZ]
    exact V.sub_mem (V.sub_mem (V.sub_mem (ma _ va) (mb _ z)) (V.smul_mem _ (ma _ h))) (V.smul_mem _ one)
  have hy : Hp*y ∈ V := by
    apply unscale V 72 (by norm_num)
    rw [opposite_yH]
    exact V.sub_mem (V.add_mem (V.add_mem (V.sub_mem (V.smul_mem _ (ma _ vy)) (mb _ h))
      (ma _ u)) (V.smul_mem _ z)) (V.smul_mem _ vc)
  have uy : Up*y ∈ V := by
    apply unscale V 72 (by norm_num)
    rw [opposite_Uy]
    exact V.add_mem (V.sub_mem (V.sub_mem (V.sub_mem (ma _ (ma _ h)) (mb _ u))
      (V.smul_mem _ (ma _ (V.add_mem one zy)))) (V.smul_mem _ h)) (V.smul_mem _ (mc _ z))
  refine ⟨vy,zy,hy,uy,h,u,opposite_square ▸ V.add_mem one zy,?_⟩
  rw [opposite_HU]
  exact V.add_mem (V.sub_mem (V.add_mem z (ma _ vy)) (V.smul_mem _ hy)) (V.smul_mem _ vc)

#print axioms right_columns
#print axioms left_columns

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 24000 in
theorem image_coefficients : Rw ∈ phi.range ∧ a ∈ phi.range ∧
    numeratorA ∈ phi.range ∧ numeratorB ∈ phi.range := by
  have pr : phi posX = Rw := by
    rw [phi_x,Rw,Yw,Algebra.smul_def,Algebra.smul_def,
      show algebraMap ℂ W 2 = 2 from map_natCast _ 2,
      show algebraMap ℂ W 3 = 3 from map_natCast _ 3,mul_one,mul_assoc (3:W)]
  have rq : phi posQ = newQ := by rw [phi,freeWeylLift_generator]; rfl
  have rz : phi momZ = newZ := by rw [phi,freeWeylLift_generator]; rfl
  have r : Rw ∈ phi.range := ⟨_,pr⟩
  have s : newZ ∈ phi.range := ⟨_,rz⟩
  have t : newQ ∈ phi.range := ⟨_,rq⟩
  have eq : numeratorA = Rw*Rw*newZ + (24:ℂ) • 1 := by
    rw [OreTable.orderFourNumerator]; abel
  refine ⟨r,phi.range.mul_mem (phi.range.mul_mem r r) r,?_,?_⟩
  · rw [eq]
    exact phi.range.add_mem (phi.range.mul_mem (phi.range.mul_mem r r) s) (phi.range.smul_mem phi.range.one_mem 24)
  · rw [←OreTable.orderSixNumerator]
    exact phi.range.smul_mem (phi.range.mul_mem r t) (5184 : ℂ)

section Right
open RankTwo.Fractions MulOpposite
local instance : Module Fᵐᵒᵖ F := Module.compHom F phiFraction.op

theorem rmul (V : Submodule Fᵐᵒᵖ F) {w j : W} (h : ofWeyl w ∈ V) (hj : j ∈ phi.range) :
    ofWeyl (w*j) ∈ V := by
  obtain ⟨b,rfl⟩ := hj
  change ofWeyl (w*phi b) ∈ V
  have stay := V.smul_mem' (op (ofWeyl b)) h
  change ofWeyl w * phiFraction (ofWeyl b) ∈ V at stay
  simpa only [map_mul,phiFraction_extends] using stay

def rightPreimage (V : Submodule Fᵐᵒᵖ F) : Submodule ℂ W where
  carrier := {x | ofWeyl x ∈ V}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; simpa only [Set.mem_ofPred_eq,map_add] using V.add_mem hx hy
  smul_mem' := by
    intro c x hx
    rw [Algebra.smul_def,Algebra.commutes]
    exact rmul V hx (phi.range.algebraMap_mem c)

theorem right_fraction_columns (V : Submodule Fᵐᵒᵖ F) (h1 : ofWeyl 1 ∈ V)
    (hz : ofWeyl Z ∈ V) (hh : ofWeyl H ∈ V) (hu : ofWeyl U ∈ V) :
    ofWeyl y ∈ V ∧ ofWeyl (y*Z) ∈ V ∧ ofWeyl (y*H) ∈ V ∧ ofWeyl (y*U) ∈ V ∧
    ofWeyl H ∈ V ∧ ofWeyl (H*Z) ∈ V ∧ ofWeyl (H*H) ∈ V ∧ ofWeyl (H*U) ∈ V :=
  right_columns (rightPreimage V) h1 hz hh hu (fun _ h => rmul V h image_coefficients.2.2.1)
    (fun _ h => rmul V h image_coefficients.2.2.2) (fun _ h => rmul V h image_coefficients.2.1)
end Right

section Left
open RankTwo.Fractions
local notation "LeftSub" => @Submodule F F _ _ (Module.compHom F phiFraction)

theorem lmul (V : LeftSub) {w j : W} (h : ofWeyl w ∈ V) (hj : j ∈ phi.range) :
    ofWeyl (j*w) ∈ V := by
  let := Module.compHom F phiFraction
  obtain ⟨b,rfl⟩ := hj
  change ofWeyl (phi b*w) ∈ V
  have stay := V.smul_mem' (ofWeyl b) h
  change phiFraction (ofWeyl b) * ofWeyl w ∈ V at stay
  simpa only [map_mul,phiFraction_extends] using stay

def leftPreimage (V : LeftSub) : Submodule ℂ W where
  carrier := {x | ofWeyl x ∈ V}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; simpa only [Set.mem_ofPred_eq,map_add] using V.add_mem hx hy
  smul_mem' := by
    intro c x hx
    rw [Algebra.smul_def]
    exact lmul V hx (phi.range.algebraMap_mem c)

theorem left_fraction_columns (V : LeftSub) (h1 : ofWeyl 1 ∈ V)
    (hz : ofWeyl Z ∈ V) (hh : ofWeyl Hp ∈ V) (hu : ofWeyl Up ∈ V) :
    ofWeyl y ∈ V ∧ ofWeyl (Z*y) ∈ V ∧ ofWeyl (Hp*y) ∈ V ∧ ofWeyl (Up*y) ∈ V ∧
    ofWeyl Hp ∈ V ∧ ofWeyl (Z*Hp) ∈ V ∧ ofWeyl (Hp*Hp) ∈ V ∧ ofWeyl (Up*Hp) ∈ V :=
  left_columns (leftPreimage V) h1 hz hh hu (fun _ h => lmul V h image_coefficients.2.2.1)
    (fun _ h => lmul V h image_coefficients.2.2.2) (fun _ h => lmul V h image_coefficients.2.1)
end Left

#print axioms right_fraction_columns
#print axioms left_fraction_columns
end
end RankTwoAudit.LongitudinalSpan
