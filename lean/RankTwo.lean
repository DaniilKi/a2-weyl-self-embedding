import Transverse
import TransverseRows

namespace RankTwo

open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Universal
noncomputable section

private theorem gen_br (i j : Fin 2 ⊕ Fin 2) :
    gen i * gen j - gen j * gen i = algebraMap ℂ W (Matrix.J (Fin 2) ℂ i j) :=
  freeWeylGenerator_commutator _ _ _

private def bracket (u v : W) := u*v-v*u
private theorem scaleBracket (a b : ℂ) (u v : W) :
    bracket (a • u) (b • v) = (a*b) • bracket u v := by
  simp only [bracket, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub, mul_comm b a]

attribute [local irreducible] sVal tVal dVal newR newQ newP newZ

private theorem outputRelations :
    Commute newR newQ ∧ Commute newP newZ ∧ Commute newP newQ ∧ Commute newZ newR ∧
    newP*newR = newR*newP+1 ∧ newZ*newQ = newQ*newZ+1 := by
  obtain ⟨_, hpz, hpq⟩ := LaurentChart.brackets_of_numerators newZ newQ newP
    OreTable.orderFourNumerator OreTable.orderSixNumerator OreTable.transverseNumerator
  have dr := transverseBracket source
  have rs := sub_eq_zero.mpr (commuteOperatorR source opS).eq
  have rt := sub_eq_zero.mpr (commuteOperatorR source opT).eq
  change bracket (dVal source) (rVal source) = (denL : W) at dr
  rw [← sVal] at rs
  change bracket (rVal source) (sVal source) = 0 at rs
  rw [← tVal] at rt
  change bracket (rVal source) (tVal source) = 0 at rt
  have scaleOne (c : ℂ) (u v : W) :
      bracket u (c • v) = c • bracket u v := by simpa using scaleBracket 1 c u v
  have oneScale (c : ℂ) (u v : W) :
      bracket (c • u) v = c • bracket u v := by simpa using scaleBracket c 1 u v
  have hrq : bracket newR newQ = 0 := by rw [newR,newQ,scaleOne,rt]; simp
  have hrz : bracket newR newZ = 0 := by rw [newR,newZ,scaleOne,rs]; simp
  have num (n : Int) : (n : W) = (n : ℂ) • (1 : W) := by simp [Algebra.smul_def]
  have hpr : bracket newP newR = 1 := by
    rw [newP,newR,oneScale,dr]
    rw [num, smul_smul]
    norm_num [denL]
  have hzq : bracket newZ newQ = 1 := OreTable.originalCanonicalPair
  exact ⟨sub_eq_zero.mp hrq,sub_eq_zero.mp hpz,
    sub_eq_zero.mp hpq,(sub_eq_zero.mp hrz).symm,
    by simpa [add_comm] using sub_eq_iff_eq_add.mp hpr,
    by simpa [add_comm] using sub_eq_iff_eq_add.mp hzq⟩

def output_frame : Frame W :=
  ⟨newR,newQ,newP,newZ,outputRelations.1,outputRelations.2.1,
    outputRelations.2.2.1,outputRelations.2.2.2.1,
    outputRelations.2.2.2.2.1,outputRelations.2.2.2.2.2⟩

def generators (s : Frame W) : Fin 2 ⊕ Fin 2 → W
  | .inl i => ![s.x,s.q] i
  | .inr i => ![s.p,s.z] i

theorem generators_rel (s : Frame W) (i j : Fin 2 ⊕ Fin 2) :
    ringCommutator (generators s i) (generators s j) = algebraMap ℂ W (Matrix.J (Fin 2) ℂ i j) := by
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [generators, ringCommutator, Matrix.J, s.xq.eq, s.pz.eq, s.pq.eq,
      s.zx.eq, s.px, s.zq]

def phi : W →ₐ[ℂ] W := freeWeylLift _ (generators output_frame) (generators_rel output_frame)

theorem phi_x : phi posX = posX*(2-3*posX*posQ) := by
  rw [phi, freeWeylLift_generator]
  change newR = _
  rw [newR, rVal]
  have two : (2:W) = 1+1 := by norm_num
  have three : (3:W) = 1+1+1 := by norm_num
  change (2:Int) • (posX^1*posQ^0) + ((-3:Int) • (posX^2*posQ^1) + 0) = _
  have iz2 : (2:Int) = 1+1 := by decide
  have iz3 : (-3:Int) = -(1+1+1) := by decide
  simp only [iz2, iz3, neg_smul, add_zsmul, one_smul, pow_one, pow_zero,
    pow_two, two, three, sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one,
    mul_neg, mul_assoc, add_zero]
  <;> abel_nf <;> simp only [mul_smul_comm]


theorem rankTwoCounterexample :
    ∃ F : WeylAlg ℂ 2 →ₐ[ℂ] WeylAlg ℂ 2, Function.Injective F ∧ ¬Function.Surjective F := by
  haveI := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  exact ⟨phi, phi.toRingHom.injective, not_onto phi phi_x⟩

#print axioms rankTwoCounterexample
end
end RankTwo
