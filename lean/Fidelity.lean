import RankTwo
import TransverseRows

/-!
# Model-fidelity lemmas for Paper 01 (the A_2 self-embedding)

Purpose: make the correspondence between the Lean objects and the objects written in the paper
explicit and checked, wherever it can be stated as a Lean theorem.  Nothing here is new mathematics;
every declaration either re-exports an existing checked theorem under the paper's name or proves a
short identity from the existing ones.  This file adds NO axiom.

Dictionary (Lean -> paper):

* `W = WeylAlg C 2`, generators `posX, posQ, momP, momZ`            -> A_2(C) with x, q, d_x, d_q.
* `OreTable.rep : W ->a[C] End(C[x,q])`                             -> the standard action on polynomials.
* `Yw, Rw`                                                          -> y = 2 - 3xq,  r = x y.
* `betaW`                                                           -> V - 9 q^2 with V = 3x^2 d_x + (2-6xq) d_q.
* `Hw, Kw, Jw, Zw`                                                  -> H, K, J = (H-1)/y^2, Z = y J (H+1) = y^{-1}(H^2-1)  (see CAVEAT).
* `numeratorA, numeratorB`                                          -> A = Z^2+24K,  B = ZA + 12HZ + 216y.

CAVEAT (referee correction C1, 6 December 2026).  `Hw, Kw, Zw` are the Lean operators of `LaurentChart`, defined
through `hW` and `betaW = V - 9 q^2`; they are NOT defined by the paper's formula `H = b - r^2 V/3 - x r^2/2`.  The
theorems below (`H_and_Z_factorisations`, `S_numerator`, `T_numerator`, `D_numerator`) are therefore identities between
the Lean operators `Hw, Kw, Zw` and `newZ, newQ, newP`.  That the Lean operators `Hw, Kw, Zw` are the operators H, K_0, Z of
sections 1-2 of the paper is NOT a Lean theorem: it is checked by the exact computation
`checks/check_paper_vs_lean_tables.py` (own implementation of A_2(Q)), outside Lean.
* `newR, newQ, newP, newZ` (= phi x, phi q, phi d_x, phi d_q)         -> R, T, D, S of the paper.
* `RankTwo.phi`                                                     -> the endomorphism Phi of the paper.
-/

open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Universal

namespace RankTwo.Fidelity
noncomputable section
open LaurentChart

/-- The six defining relations of `A_2` hold in the Lean model. -/
theorem weyl_relations :
    momP * posX - posX * momP = 1 ∧ momZ * posQ - posQ * momZ = 1 ∧
    posX * posQ = posQ * posX ∧ momP * momZ = momZ * momP ∧
    momP * posQ = posQ * momP ∧ momZ * posX = posX * momZ :=
  ⟨xp_rel, zq_rel, source.xq.eq, source.pz.eq, source.pq.eq, zx_rel⟩

/-- The Lean Weyl algebra acts faithfully on `C[x,q]` with x, q acting by multiplication and
`momP, momZ` by the partial derivatives: it is the genuine Weyl algebra, not a quotient or a degenerate ring. -/
theorem faithful_polynomial_representation :
    Function.Injective OreTable.rep ∧
    OreTable.rep posX = OreTable.mulOp OreTable.x ∧ OreTable.rep posQ = OreTable.mulOp OreTable.q ∧
    OreTable.rep momP = OreTable.px ∧ OreTable.rep momZ = OreTable.pq :=
  ⟨OreTable.faithful, OreTable.rep_x, OreTable.rep_q, OreTable.rep_p, OreTable.rep_z⟩

/-- `phi` sends x, q, d_x, d_q to the four operators R, T, D, S of the paper. -/
theorem phi_on_generators :
    phi posX = newR ∧ phi posQ = newQ ∧ phi momP = newP ∧ phi momZ = newZ :=
  ⟨by rw [phi, freeWeylLift_generator]; rfl, by rw [phi, freeWeylLift_generator]; rfl,
   by rw [phi, freeWeylLift_generator]; rfl, by rw [phi, freeWeylLift_generator]; rfl⟩

/-- Paper, section 1: `H - 1 = y^2 J` and `y Z = H^2 - 1`, for the Lean operators `Hw, Jw, Zw` (see the CAVEAT). -/
theorem H_and_Z_factorisations : Hw - 1 = Yw * Yw * Jw ∧ Yw * Zw = Hw * Hw - 1 :=
  ⟨H_factor, Z_factor⟩

/-- Paper, equation (1) and the definition of S: `r^2 S = A - 24`, where `A = Z^2 + 24 K`, for the LEAN operators `Zw, Kw`
(identification with the paper's Z, K_0 by Python only; see the CAVEAT above). -/
theorem S_numerator : Rw * Rw * newZ = (Zw * Zw + (24 : ℂ) • Kw) - (24 : ℂ) • 1 :=
  OreTable.orderFourNumerator

/-- Paper, definition of T: `5184 r T = B`, where `B = Z A + 12 H Z + 216 y`, for the LEAN operators `Zw, Kw, Hw`
(identification with the paper's operators by Python only; see the CAVEAT above). -/
theorem T_numerator :
    (5184 : ℂ) • (Rw * newQ) =
      Zw * (Zw * Zw + (24 : ℂ) • Kw) + (12 : ℂ) • (Hw * Zw) + (216 : ℂ) • Yw :=
  OreTable.orderSixNumerator

/-- Paper, transverse operator: `5 r^4 D = r^3 E - Z - 4 r^3 S T + 144 r T + 4 r^3`.  Lean packages the right
side as `numeratorD S T`; `numeratorD_unfold` spells it out (`EulerW` is the paper's `r^3 E`). -/
theorem numeratorD_unfold (s t : W) :
    numeratorD s t = EulerW - Zw - (4 : ℂ) • (Rw * Rw * Rw * s * t) + (144 : ℂ) • (Rw * t) + (4 : ℂ) • (Rw * Rw * Rw) :=
  rfl

theorem D_numerator :
    (5 : ℂ) • (Rw * Rw * Rw * Rw * newP) = numeratorD newZ newQ :=
  OreTable.transverseNumerator

/-- The six brackets of the paper: with R = phi x, T = phi q, D = phi d_x, S = phi d_q.
([S,T] = 1 appears as `newZ * newQ - newQ * newZ`; the others come from `outputRelations`, which is private,
so they are re-derived from `phi` being an algebra homomorphism.) -/
theorem output_brackets :
    newP * newR - newR * newP = 1 ∧ newZ * newQ - newQ * newZ = 1 ∧
    newR * newQ = newQ * newR ∧ newR * newZ = newZ * newR ∧
    newP * newZ = newZ * newP ∧ newP * newQ = newQ * newP := by
  obtain ⟨hx, hq, hp, hz⟩ := phi_on_generators
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := weyl_relations
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hp, ← hx, ← map_mul, ← map_mul, ← map_sub, h1, map_one]
  · rw [← hz, ← hq, ← map_mul, ← map_mul, ← map_sub, h2, map_one]
  · rw [← hx, ← hq, ← map_mul, ← map_mul, h3]
  · rw [← hx, ← hz, ← map_mul, ← map_mul, ← h6]
  · rw [← hp, ← hz, ← map_mul, ← map_mul, h4]
  · rw [← hp, ← hq, ← map_mul, ← map_mul, h5]

/-- The Lean theorem read back in the paper's words. -/
theorem paper_main_statement :
    ∃ F : WeylAlg ℂ 2 →ₐ[ℂ] WeylAlg ℂ 2, Function.Injective F ∧ ¬ Function.Surjective F ∧
      F posX = newR ∧ F posQ = newQ ∧ F momP = newP ∧ F momZ = newZ := by
  haveI := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  obtain ⟨hx, hq, hp, hz⟩ := phi_on_generators
  exact ⟨phi, phi.toRingHom.injective, not_onto phi phi_x, hx, hq, hp, hz⟩

end
end RankTwo.Fidelity

#print axioms RankTwo.Fidelity.weyl_relations
#print axioms RankTwo.Fidelity.faithful_polynomial_representation
#print axioms RankTwo.Fidelity.phi_on_generators
#print axioms RankTwo.Fidelity.H_and_Z_factorisations
#print axioms RankTwo.Fidelity.S_numerator
#print axioms RankTwo.Fidelity.T_numerator
#print axioms RankTwo.Fidelity.numeratorD_unfold
#print axioms RankTwo.Fidelity.D_numerator
#print axioms RankTwo.Fidelity.output_brackets
#print axioms RankTwo.Fidelity.paper_main_statement
