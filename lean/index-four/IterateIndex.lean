import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Ring.Opposite
import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Indices of the iterates (Paper 01, Theorem, last sentence: index `4^n` for `Phi^n`)

Abstract, field-independent tower law.  For a division ring `R`, an `R`-module `M` and a ring endomorphism
`f` of `R`, write `d_M(f)` for the dimension of `M` as an `R`-module through `f`
(`Module.compHom M f`: `r • m = f r • m`).  Then for two endomorphisms

  `d_M(f ∘ g) = d_R(g) * d_M(f)`.

(This is the tower `R --g--> R --f--> M`.)  Consequently, if `d_R(f) = d_M(f) = d` then `d_M(f^n) = d^n`.
For `F = Frac A_2(C)`, `phi = phiFraction`, `d = 4` (from `PhysicalIndex.indices`) this gives the indices `4^n`
of the iterates on both sides; the application is in `IterateIndexApply.lean`.
Pure Lean/Mathlib; no new axiom.
-/

set_option warn.classDefReducibility false

namespace IterateIndex

section Tower
variable {R : Type*} [DivisionRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The three module structures of the tower (not instances, to avoid clashes). -/
def mFK (g : R →+* R) : Module R R := Module.compHom R g
def mKA (f : R →+* R) : Module R M := Module.compHom M f
def mFA (f g : R →+* R) : Module R M := Module.compHom M (f.comp g)

theorem tower_scalar (f g : R →+* R) :
    @IsScalarTower R R M (mFK g).toSMul (mKA (M := M) f).toSMul (mFA (M := M) f g).toSMul := by
  refine @IsScalarTower.mk R R M (mFK g).toSMul (mKA (M := M) f).toSMul (mFA (M := M) f g).toSMul ?_
  intro r s m
  change f (g r * s) • m = (f (g r)) • (f s • m)
  rw [map_mul, mul_smul]

/-- Tower law for restriction of scalars along composed endomorphisms. -/
theorem finrank_comp (f g : R →+* R) :
    @Module.finrank R M _ _ (Module.compHom M (f.comp g)) =
      @Module.finrank R R _ _ (Module.compHom R g) * @Module.finrank R M _ _ (Module.compHom M f) := by
  have h1 : @Module.Free R R _ _ (mFK g) := @Module.Free.of_divisionRing R R _ _ (mFK g)
  have h2 : @Module.Free R M _ _ (mKA (M := M) f) := @Module.Free.of_divisionRing R M _ _ (mKA (M := M) f)
  exact (@Module.finrank_mul_finrank R R M _ _ _ (mFK g) (mKA (M := M) f) (mFA (M := M) f g)
    (tower_scalar f g) _ _ h1 h2).symm

/-- Powers: if `d_R(f) = d_M(f) = d` then `d_M(f^(n+1)) = d^(n+1)`. -/
theorem finrank_pow (f : R →+* R) (d : ℕ)
    (hR : @Module.finrank R R _ _ (Module.compHom R f) = d)
    (hM : @Module.finrank R M _ _ (Module.compHom M f) = d) (n : ℕ) :
    @Module.finrank R M _ _ (Module.compHom M (f ^ (n + 1))) = d ^ (n + 1) := by
  induction n with
  | zero => rw [zero_add, pow_one, pow_one]; exact hM
  | succ n ih =>
    rw [pow_succ f (n + 1), RingHom.mul_def, finrank_comp, hR, ih, pow_succ d (n + 1), mul_comm]

end Tower

end IterateIndex

#print axioms IterateIndex.finrank_comp
#print axioms IterateIndex.finrank_pow
