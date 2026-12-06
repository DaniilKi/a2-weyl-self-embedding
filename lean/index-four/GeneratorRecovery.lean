import PhysicalTransverseRows
import DivisionSpan

/-! Recover the four physical generators in any inverse-closed multiplier
subring after the longitudinal and transverse multiplier tests. -/
namespace RankTwoAudit.GeneratorRecovery
open RankTwo RankTwo.Fractions RankTwo.LaurentChart TransverseRows
noncomputable section

def pre (U : Subring F) (hc : ∀ c : ℂ, ofWeyl (algebraMap ℂ W c) ∈ U) : Subalgebra ℂ W where
  toSubsemiring := (U.comap ofWeyl).toSubsemiring
  algebraMap_mem' := hc

theorem cancel (U : Subring F) (hc : ∀ c : ℂ, ofWeyl (algebraMap ℂ W c) ∈ U)
    (hinv : ∀ a ∈ U, a⁻¹ ∈ U) {a b : W} (hn : ofWeyl a ≠ 0)
    (ha : a ∈ pre U hc) (hab : a*b ∈ pre U hc) : b ∈ pre U hc := by
  change ofWeyl a ∈ U at ha
  change ofWeyl (a*b) ∈ U at hab
  rw [map_mul] at hab
  exact (by simpa only [inv_mul_cancel_left₀ hn] using U.mul_mem (hinv _ ha) hab : ofWeyl b ∈ U)

private theorem rw_ne : Rw ≠ 0 := by
  intro h
  have eq := congrArg (fun w : W => chart w (fun _ _ => 1) 1 0) h
  simpa [chart_r,mon] using eq

theorem coordinates (B : Subalgebra ℂ W)
    (divide : ∀ {a b : W}, a ≠ 0 → a ∈ B → a*b ∈ B → b ∈ B)
    (r : Rw ∈ B) (y : Yw ∈ B) : posX ∈ B ∧ posQ ∈ B := by
  have yn : Yw ≠ 0 := fun h => rw_ne (by simp [Rw,h])
  have xn : posX ≠ 0 := fun h => rw_ne (by simp [Rw,h])
  have x := divide yn y (y_x.symm ▸ r)
  have scaled : (3:ℂ) • (posX*posQ) ∈ B := by
    have h := B.sub_mem (B.smul_mem B.one_mem (2:ℂ)) y
    simpa only [Yw,sub_sub_cancel] using h
  have xq : posX*posQ ∈ B := by
    simpa [smul_smul] using B.smul_mem scaled ((3:ℂ)⁻¹)
  exact ⟨x,divide xn x xq⟩

local macro "member" : tactic => `(tactic|
  repeat' first
    | assumption
    | exact Subalgebra.one_mem _
    | apply Subalgebra.add_mem _
    | apply Subalgebra.sub_mem _
    | apply Subalgebra.mul_mem _
    | apply Subalgebra.smul_mem _)

theorem longitudinal (B : Subalgebra ℂ W)
    (divide : ∀ {a b : W}, a ≠ 0 → a ∈ B → a*b ∈ B → b ∈ B)
    (r : Rw ∈ B) (y : Yw ∈ B) (h : Hw ∈ B) :
    posX ∈ B ∧ Kw ∈ B ∧ Zw ∈ B ∧ Hp ∈ B ∧ Zw - (9:ℂ) • (Yw*Kw) ∈ B := by
  obtain ⟨x,_⟩ := coordinates B divide r y
  have k : Kw ∈ B := by unfold Kw; member
  have z : Zw ∈ B := by
    apply divide (fun he => rw_ne (by simp [Rw,he])) y
    rw [Z_factor]; member
  exact ⟨x,k,z,by unfold Hp; member,by member⟩

theorem original_H (B : Subalgebra ℂ W)
    (divide : ∀ {a b : W}, a ≠ 0 → a ∈ B → a*b ∈ B → b ∈ B)
    (r : Rw ∈ B) (y : Yw ∈ B) (hp : Hp ∈ B) : Hw ∈ B := by
  obtain ⟨x,_⟩ := coordinates B divide r y
  have h := B.sub_mem hp (B.mul_mem (B.mul_mem x r) r)
  simpa [Hp] using h

private theorem bracket_product (a b c : W) :
    a*(b*c)-(b*c)*a = (a*b-b*a)*c+b*(a*c-c*a) := by
  simp only [sub_mul,mul_sub,mul_assoc]
  abel

def rightFamily : Fin 4 → W := ![1,Zw,Hw,Hw*Zw]
def leftFamily : Fin 4 → W := ![1,Zw,Hp,Zw*Hp]

theorem commutators (B : Subalgebra ℂ W)
    (divide : ∀ {a b : W}, a ≠ 0 → a ∈ B → a*b ∈ B → b ∈ B)
    (r : Rw ∈ B) (y : Yw ∈ B) (h : Hw ∈ B) :
    (∀ i, E0*rightFamily i-rightFamily i*E0 ∈ B) ∧
    (∀ i, E0*leftFamily i-leftFamily i*E0 ∈ B) := by
  obtain ⟨x,k,z,hp,_⟩ := longitudinal B divide r y h
  have bz : E0*Zw-Zw*E0 ∈ B := by rw [e0_Z]; member
  have bh : E0*Hw-Hw*E0 ∈ B := by rw [e0_H]; member
  have bp : E0*Hp-Hp*E0 ∈ B := by rw [e0_Hp]; member
  have one : E0*1-1*E0 ∈ B := by simp
  have hz : E0*(Hw*Zw)-(Hw*Zw)*E0 ∈ B := by rw [bracket_product]; member
  have zp : E0*(Zw*Hp)-(Zw*Hp)*E0 ∈ B := by rw [bracket_product]; member
  constructor
  · intro i
    fin_cases i
    exacts [one,bz,bh,hz]
  · intro i
    fin_cases i
    exacts [one,bz,bp,zp]

theorem momenta (B : Subalgebra ℂ W)
    (divide : ∀ {a b : W}, a ≠ 0 → a ∈ B → a*b ∈ B → b ∈ B)
    (r : Rw ∈ B) (y : Yw ∈ B) (h : Hw ∈ B) (e : E0 ∈ B) : momP ∈ B ∧ momZ ∈ B := by
  obtain ⟨x,q⟩ := coordinates B divide r y
  have k : Kw ∈ B := by unfold Kw; member
  have b : bW ∈ B := by unfold bW; member
  have integ : integralW ∈ B := by unfold integralW; member
  have eu : EulerW ∈ B := by
    have eq : EulerW = E0 + (9:ℂ) • (Yw*Kw) := by unfold E0; abel
    rw [eq]; member
  have pe : physE ∈ B := by unfold physE; member
  have r2 := B.mul_mem r r
  have r2n := mul_ne_zero rw_ne rw_ne
  have v : vec ∈ B := by
    apply divide r2n r2
    rw [vec_from_K]; member
  have a11 : c11 ∈ B := by unfold c11; member
  have a12 : c12 ∈ B := by unfold c12; member
  have a21 : c21 ∈ B := by unfold c21; member
  have a22 : c22 ∈ B := by unfold c22; member
  have recover (t : W) (ht : (-5:ℂ) • (Rw*Rw*Rw*Rw*t) ∈ B) : t ∈ B := by
    apply divide (mul_ne_zero (mul_ne_zero r2n rw_ne) rw_ne) (B.mul_mem (B.mul_mem r2 r) r)
    simpa [smul_smul] using B.smul_mem ht ((-5:ℂ)⁻¹)
  constructor
  · apply recover; rw [←recover_p]; member
  · apply recover; rw [←recover_z]; member

#print axioms cancel
#print axioms coordinates
#print axioms momenta
end
end RankTwoAudit.GeneratorRecovery
