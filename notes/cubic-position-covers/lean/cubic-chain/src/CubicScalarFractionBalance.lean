import CubicNormalizedFraction
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import CubicAmbientChart
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis.Weyl
noncomputable section

private theorem order_unique {f : A} {n m : ℕ} {T : longitudinal}
    (hn : exactComponentOrder f n T) (hm : exactComponentOrder f m T) : n = m := by
  have le {i j : ℕ} (hi : exactComponentOrder f i T) (hj : exactComponentOrder f j T) : j ≤ i := by
    by_contra! h
    exact hi.2 (fun a => (pow_dvd_pow f h).trans (hj.1 a))
  exact Nat.le_antisymm (le hm hn) (le hn hm)

private theorem scalar_shift (f c : A) (hf : Prime f) (hc : c ≠ 0)
    (n : ℕ) (T : longitudinal) (h : exactComponentOrder f n T) :
    exactComponentOrder f (multiplicity f c + n) (coefficient c*T) := by
  classical
  have finite := FiniteMultiplicity.of_prime_left hf hc
  have shift (i : ℕ) : orderAtLeast f (multiplicity f c+i) (coefficient c*T) ↔
      orderAtLeast f i T := by
    unfold orderAtLeast
    apply forall_congr'
    intro b
    change f^(multiplicity f c+i) ∣ c*T.val b ↔ _
    rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
        emultiplicity_mul hf, finite.emultiplicity_eq_multiplicity, Nat.cast_add]
    exact ENat.add_le_add_iff_left (by simp)
  exact ⟨(shift n).mpr h.1,fun hn => h.2 ((shift (n+1)).mp (by simpa [Nat.add_assoc] using hn))⟩

/-- Every nonzero rational position fraction d⁻¹p in a regular Weyl division
subring has equal component orders, measured on its actual chart polynomials. -/
theorem scalar_fraction_balance (φ : WeylAlg ℚ 1 →ₐ[ℚ] longitudinal)
    (p d : A) (hp : p ≠ 0) (hd : d ≠ 0) (z : Ambient)
    (mem : z ∈ Subfield.closure (Set.range (embedChart.comp (polynomialMap φ))))
    (frac : embedChart (coefficient d)*z = embedChart (coefficient p)) :
    (multiplicity x p : ℤ) - multiplicity x d =
      (multiplicity y p : ℤ) - multiplicity y d := by
  have cp : embedChart (coefficient p) ≠ 0 := by
    intro h
    have eqn := embedChart_injective (h.trans embedChart.map_zero.symm)
    have out := congrArg (fun T : longitudinal => T.val 1) eqn
    change p * 1 = 0 at out
    exact hp (by simpa using out)
  have hz : z ≠ 0 := fun h => cp (by rw [← frac,h,mul_zero])
  obtain ⟨s,t,ht,H⟩ := clear_weyl_polynomial_closure _ mem
  change embedChart (polynomialMap φ t) ≠ 0 at ht
  change z * embedChart (polynomialMap φ t) = embedChart (polynomialMap φ s) at H
  have he : coefficient p * polynomialMap φ t = coefficient d * polynomialMap φ s := by
    apply embedChart_injective
    rw [map_mul,map_mul,← frac,mul_assoc,H]
  have t0 : polynomialMap φ t ≠ 0 := fun h => ht (by rw [h,map_zero])
  have s0 : polynomialMap φ s ≠ 0 := fun h => (mul_ne_zero hz ht) (H.trans (by rw [h,map_zero]))
  obtain ⟨i,ix,iy⟩ := exact_orders_agree φ t t0
  obtain ⟨j,jx,jy⟩ := exact_orders_agree φ s s0
  have comp (f : A) (hf : Prime f) (hi : exactComponentOrder f i (polynomialMap φ t))
      (hj : exactComponentOrder f j (polynomialMap φ s)) :
      multiplicity f p + i = multiplicity f d + j := by
    have lhs := scalar_shift f p hf hp i _ hi
    rw [he] at lhs
    exact order_unique lhs (scalar_shift f d hf hd j _ hj)
  have hx := comp x prime_x ix jx
  have hy := comp y prime_y iy jy
  omega

end
end CubicComponentBalance.Chart
