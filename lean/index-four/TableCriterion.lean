import GeneratorRecovery
import LongitudinalSpan

/-! A polynomial criterion for the upper bound on each side. B denotes
the polynomial preimage of the multiplier ring; V is the preimage of the
four-dimensional candidate span. -/
namespace RankTwoAudit.TableCriterion
open RankTwo RankTwo.LaurentChart RankTwoAudit.TransverseRows GeneratorRecovery
open AlgebraicAnalysis.Weyl.Universal
noncomputable section

set_option maxRecDepth 24000 in
theorem transverse_image : imagePart ∈ phi.range := by
  let B := phi.range
  have r : Rw ∈ B := LongitudinalSpan.image_coefficients.1
  have s : newZ ∈ B := ⟨momZ,by change phi momZ = newZ; rw [phi,freeWeylLift_generator]; rfl⟩
  have t : newQ ∈ B := ⟨posQ,by change phi posQ = newQ; rw [phi,freeWeylLift_generator]; rfl⟩
  have d : newP ∈ B := ⟨momP,by change phi momP = newP; rw [phi,freeWeylLift_generator]; rfl⟩
  have r3 := B.mul_mem (B.mul_mem r r) r
  have r4 := B.mul_mem r3 r
  exact B.sub_mem (B.sub_mem (B.add_mem (B.smul_mem (B.mul_mem r4 d) (5:ℂ))
    (B.smul_mem (B.mul_mem (B.mul_mem r3 s) t) (4:ℂ))) (B.smul_mem (B.mul_mem r t) (144:ℂ)))
    (B.smul_mem r3 (4:ℂ))

private theorem right_sum (V : Submodule ℂ W) (e j c n : W)
    (eq : n=j+c) (a : e*j ∈ V) (b : e*c ∈ V) : e*n ∈ V := by
  rw [eq,mul_add]
  exact V.add_mem a b

private theorem left_sum (V : Submodule ℂ W) (e j c n : W)
    (eq : n=j+c) (a : j*e ∈ V) (b : c*e ∈ V) : n*e ∈ V := by
  rw [eq,add_mul]
  exact V.add_mem a b

private abbrev divides (B : Subalgebra ℂ W) :=
  ∀ {a b : W}, a ≠ 0 → a ∈ B → a*b ∈ B → b ∈ B

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem right (B : Subalgebra ℂ W) (V : Submodule ℂ W) (divide : divides B)
    (inSpan : ∀ w ∈ B, w ∈ V)
    (table : ∀ a : W, (∀ i, a*rightFamily i ∈ V) → a ∈ B)
    (image : ∀ e ∈ V, ∀ a ∈ phi.range, e*a ∈ V)
    (r : Rw ∈ B) (y : Yw ∈ B) (h : Hw ∈ B) :
    posX ∈ B ∧ posQ ∈ B ∧ momP ∈ B ∧ momZ ∈ B := by
  obtain ⟨_,_,z,_,c⟩ := longitudinal B divide r y h
  have basis (i : Fin 4) : rightFamily i ∈ B := by
    fin_cases i
    exacts [B.one_mem,z,h,B.mul_mem h z]
  have e0 : E0 ∈ B := by
    apply table
    intro i
    have e := basis i
    have a := image _ (inSpan _ e) _ transverse_image
    have b := inSpan _ (B.mul_mem e c)
    have eq := right_sum V (rightFamily i) imagePart (Zw-(9:ℂ) • (Yw*Kw)) E0 E0_split a b
    have comm := inSpan _ ((commutators B divide r y h).1 i)
    simpa only [sub_add_cancel] using V.add_mem comm eq
  exact ⟨(coordinates B divide r y).1,(coordinates B divide r y).2,momenta B divide r y h e0⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 2000000 in
theorem left (B : Subalgebra ℂ W) (V : Submodule ℂ W) (divide : divides B)
    (inSpan : ∀ w ∈ B, w ∈ V)
    (table : ∀ a : W, (∀ i, leftFamily i*a ∈ V) → a ∈ B)
    (image : ∀ e ∈ V, ∀ a ∈ phi.range, a*e ∈ V)
    (r : Rw ∈ B) (y : Yw ∈ B) (hp : Hp ∈ B) :
    posX ∈ B ∧ posQ ∈ B ∧ momP ∈ B ∧ momZ ∈ B := by
  have h := original_H B divide r y hp
  obtain ⟨_,_,z,_,c⟩ := longitudinal B divide r y h
  have basis (i : Fin 4) : leftFamily i ∈ B := by
    fin_cases i
    exacts [B.one_mem,z,hp,B.mul_mem z hp]
  have e0 : E0 ∈ B := by
    apply table
    intro i
    have e := basis i
    have a := image _ (inSpan _ e) _ transverse_image
    have b := inSpan _ (B.mul_mem c e)
    have eq := left_sum V (leftFamily i) imagePart (Zw-(9:ℂ) • (Yw*Kw)) E0 E0_split a b
    have comm := inSpan _ ((commutators B divide r y h).2 i)
    simpa only [sub_sub_cancel] using V.sub_mem eq comm
  exact ⟨(coordinates B divide r y).1,(coordinates B divide r y).2,momenta B divide r y h e0⟩

#print axioms transverse_image
#print axioms right
#print axioms left
end
end RankTwoAudit.TableCriterion
