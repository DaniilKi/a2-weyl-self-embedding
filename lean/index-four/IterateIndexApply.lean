import PhysicalIndex
import IterateIndex

/-!
# Indices of the iterates `Phi^n` (Paper 01): `4^n` on both sides, from the index-four theorem

Input (already in the Lean development, `RankTwoAudit.PhysicalIndex.indices`):

* `imageLeftDimension = 4`  : `dim_F F = 4` with `F` acting through `phiFraction` on the left;
* `dim_{F^op} F = 4`        : the same on the right (`F^op` acts through `phiFraction.op`).

Output (this file, with the abstract tower law of `IterateIndex.lean`): for every `n ≥ 1`

* `left_iterates  n : dim_F F  through phiFraction^n = 4^n`,
* `right_iterates n : dim_{F^op} F through (phiFraction.op)^n = 4^n`  (and `(phiFraction^n).op = (phiFraction.op)^n`).

Here `F = Frac A_2(C)` (Lean: `LeftFractionsᵐᵒᵖ`), `phiFraction` the extension of `Phi`.  The statement is about the
division-ring dimension of `F` over the subfield `phi^n(F)`, which is the index in the paper's sense.
No new axiom; the new content is only the tower law (pure algebra) and one opposite-ring linear equivalence.
-/

open RankTwo RankTwo.Fractions MulOpposite

namespace RankTwoAudit.IterateIndexApply
noncomputable section

/-- Left index of the iterates. -/
theorem left_iterates (n : ℕ) :
    @Module.finrank F F _ _ (Module.compHom F (phiFraction ^ (n + 1))) = 4 ^ (n + 1) := by
  obtain ⟨_, hl⟩ := RankTwoAudit.PhysicalIndex.indices
  exact IterateIndex.finrank_pow (R := F) (M := F) phiFraction 4 hl hl n

/-- `F^op`, acting on itself through `phiFraction.op`, has the same dimension as `F` with the right action. -/
theorem opposite_self_dimension :
    @Module.finrank Fᵐᵒᵖ Fᵐᵒᵖ _ _ (Module.compHom Fᵐᵒᵖ phiFraction.op) = 4 := by
  obtain ⟨hr, _⟩ := RankTwoAudit.PhysicalIndex.indices
  letI iA : Module Fᵐᵒᵖ Fᵐᵒᵖ := Module.compHom Fᵐᵒᵖ phiFraction.op
  letI iB : Module Fᵐᵒᵖ F := Module.compHom F phiFraction.op
  let e : Fᵐᵒᵖ ≃ₗ[Fᵐᵒᵖ] F :=
    { toFun := MulOpposite.unop
      invFun := MulOpposite.op
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq]
  exact hr

theorem op_pow (k : ℕ) : (phiFraction ^ k).op = phiFraction.op ^ k := by
  induction k with
  | zero => exact RingHom.ext fun _ => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    exact RingHom.ext fun _ => rfl

/-- Right index of the iterates. -/
theorem right_iterates (n : ℕ) :
    @Module.finrank Fᵐᵒᵖ F _ _ (Module.compHom F (phiFraction.op ^ (n + 1))) = 4 ^ (n + 1) := by
  obtain ⟨hr, _⟩ := RankTwoAudit.PhysicalIndex.indices
  exact IterateIndex.finrank_pow (R := Fᵐᵒᵖ) (M := F) phiFraction.op 4 opposite_self_dimension hr n

end
end RankTwoAudit.IterateIndexApply

#print axioms RankTwoAudit.IterateIndexApply.left_iterates
#print axioms RankTwoAudit.IterateIndexApply.opposite_self_dimension
#print axioms RankTwoAudit.IterateIndexApply.op_pow
#print axioms RankTwoAudit.IterateIndexApply.right_iterates
