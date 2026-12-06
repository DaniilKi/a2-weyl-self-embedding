import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace CubicRotationTrace
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- The twisted first difference p(n) − w p(n+1). -/
def difference (w : K) : K[X] →ₗ[K] K[X] := LinearMap.id - w • taylor 1

theorem difference_bijective (w : K) (hw : w ≠ 1) : Function.Bijective (difference w) := by
  have inj : Function.Injective (difference w) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro p hp
    change p - w • taylor 1 p = 0 at hp
    have h := congrArg (fun q : K[X] => q.coeff p.natDegree) (sub_eq_zero.mp hp)
    simp only [coeff_natDegree, coeff_smul, coeff_taylor_natDegree, smul_eq_mul] at h
    by_contra hn
    exact hw (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hn) (h.symm.trans (one_mul _).symm))
  refine ⟨inj, ?_⟩
  intro p
  let n := p.natDegree+1
  let S := degreeLT K n
  have closed (f : K[X]) (hf : f ∈ S) : difference w f ∈ S := by
    apply S.sub_mem hf
    apply S.smul_mem
    exact mem_degreeLT.mpr (by simpa using mem_degreeLT.mp hf)
  let T : S →ₗ[K] S := (difference w).restrict closed
  let := Module.Finite.of_basis (degreeLT.basis K n)
  have onto := T.surjective_of_injective (fun a b h => Subtype.ext (inj (congrArg Subtype.val h)))
  have hp : p ∈ S := mem_degreeLT.mpr (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_self _))
  obtain ⟨f,h⟩ := onto ⟨p,hp⟩
  exact ⟨f, congrArg Subtype.val h⟩

/-- Algebraic evaluation of the generating series for a polynomial diagonal
at w. Its defining summation identity works over an arbitrary field. -/
def traceDiagonal (w : K) (hw : w ≠ 1) : K[X] →ₗ[K] K :=
  (leval 0).comp (LinearEquiv.ofBijective _ (difference_bijective w hw)).symm.toLinearMap

theorem trace_difference (w : K) (hw : w ≠ 1) (p : K[X]) :
    traceDiagonal w hw p - w * traceDiagonal w hw (taylor 1 p) = p.eval 0 := by
  change traceDiagonal w hw p - w • traceDiagonal w hw (taylor 1 p) = _
  rw [← map_smul, ← map_sub]
  change ((LinearEquiv.ofBijective _ (difference_bijective w hw)).symm
    ((LinearEquiv.ofBijective _ (difference_bijective w hw)) p)).eval 0 = _
  rw [LinearEquiv.symm_apply_apply]

theorem trace_one_ne_zero (w : K) (hw : w ≠ 1) : traceDiagonal w hw 1 ≠ 0 := by
  intro hz
  have he := trace_difference w hw (1 : K[X])
  simp [hz] at he

/-- A shift by s leaves the trace unchanged at w^s=1 if the downward
shift annihilates the first s basis elements. -/
theorem trace_shift (w : K) (hw : w ≠ 1) (p : K[X]) (s : ℕ)
    (hzero : ∀ i : ℕ, i < s → p.eval (i : K) = 0) :
    traceDiagonal w hw p = w^s * traceDiagonal w hw (taylor (s : K) p) := by
  induction s generalizing p with
  | zero => simp
  | succ s ih =>
    have h0 := trace_difference w hw p
    rw [show p.eval 0 = 0 by simpa using hzero 0 (Nat.zero_lt_succ _), sub_eq_zero] at h0
    have ht (i : ℕ) (hi : i < s) : (taylor 1 p).eval (i : K) = 0 := by
      simpa [taylor_apply, eval_comp] using hzero (i+1) (Nat.succ_lt_succ hi)
    rw [h0,ih _ ht,taylor_taylor,pow_succ',Nat.cast_succ,mul_assoc]

/-- The two polynomial diagonals obtained from a pair of differential
monomials of opposite shifts have the same trace under cyclic permutation.
Here s is the upward shift, and j is the order of the downward term. -/
theorem opposite_diagonals (w : K) (hw : w ≠ 1) (s j k : ℕ)
    (hperiod : w^s = 1) (hs : s ≤ j) :
    traceDiagonal w hw (descPochhammer K k * taylor (s : K) (descPochhammer K j)) =
      traceDiagonal w hw (descPochhammer K j * taylor (-(s : K)) (descPochhammer K k)) := by
  let p := descPochhammer K j * taylor (-(s : K)) (descPochhammer K k)
  have zeros (i : ℕ) (hi : i < s) : p.eval (i : K) = 0 := by
    simp [p, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_of_lt (hi.trans_le hs)]
  have h := trace_shift w hw p s zeros
  rw [hperiod,one_mul] at h
  simpa [p,taylor_mul,taylor_taylor,mul_comm] using h.symm

end
end CubicRotationTrace
