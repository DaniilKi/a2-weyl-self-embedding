import CubicDescentBounds
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.PowerSeries.Order

namespace CubicDescentBounds
open Polynomial
variable {K : Type*} [Field K]

/-- The affine rotation about b permutes the roots of a semi-invariant
initial symbol with multiplicities. Starting at zero gives e distinct
points if b is nonzero and the multiplier has order e. -/
theorem affine_orbit_cost (p : K[X]) (hp : p ≠ 0) (w b c : K) (hb : b ≠ 0) (hc : c ≠ 0)
    (e : ℕ) (he : e ≠ 0) (period : IsPrimitiveRoot w e)
    (semi : p.comp (C w * X + C ((1-w)*b)) = C c*p) :
    p.rootMultiplicity 0 * e ≤ p.natDegree := by
  classical
  have hw := period.ne_zero he
  let orbit (n : ℕ) := b*(1-w^n)
  have stable (t : K) : p.rootMultiplicity (w*t + (1-w)*b) = p.rootMultiplicity t := by
    rw [← rootMultiplicity_comp_C_mul_X_add_C p w ((1-w)*b) t (isUnit_iff_ne_zero.mpr hw),
      semi, rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hc) hp),rootMultiplicity_C,zero_add]
  have mult (n : ℕ) : p.rootMultiplicity (orbit n) = p.rootMultiplicity 0 := by
    induction n with
    | zero => simp [orbit]
    | succ n ih =>
      have step : orbit (n+1) = w*orbit n+(1-w)*b := by simp [orbit,pow_succ]; ring
      rw [step, stable, ih]
  have inj : Set.InjOn orbit (Finset.range e) := by
    intro i hi j hj eqn
    apply period.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    exact sub_right_injective (mul_left_cancel₀ hb eqn)
  have cost := translated_roots_bound p ((Finset.range e).image orbit) (p.rootMultiplicity 0)
    (by intro t ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht; exact (mult i).ge)
  simpa [Finset.card_image_of_injOn inj] using cost

/-- Add l*j to every weight, so coefficient n of aᵢ has nonnegative
weight n+l*(j-i). The smallest nonempty slice is the initial symbol. -/
noncomputable def symbolSlice (a : ℕ → PowerSeries K) (j l h : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (j+1), monomial i
    (if l*(j-i) ≤ h then PowerSeries.coeff (h-l*(j-i)) (a i) else 0)

theorem coeff_symbolSlice (a : ℕ → PowerSeries K) (j l h i : ℕ) :
    (symbolSlice a j l h).coeff i = if i ≤ j ∧ l*(j-i) ≤ h then
      PowerSeries.coeff (h-l*(j-i)) (a i) else 0 := by
  classical
  simp [symbolSlice,finsetSum_coeff,coeff_monomial,Finset.sum_ite_eq',Nat.lt_succ_iff,ite_and]

/-- Bound on the true leading coefficient of a regular formal operator.
The remaining local geometric input is the affine transformation law
for its lowest nonzero slice after the irregular momentum translation. -/
theorem leading_order_from_affine_initial (a : ℕ → PowerSeries K) (j l e : ℕ)
    (he : e ≠ 0) (top : a j ≠ 0)
    (action : ∀ h, symbolSlice a j l h ≠ 0 → (∀ t < h, symbolSlice a j l t = 0) →
      ∃ w b c : K, b ≠ 0 ∧ c ≠ 0 ∧ IsPrimitiveRoot w e ∧
        (symbolSlice a j l h).comp (C w * X + C ((1-w)*b)) = C c * symbolSlice a j l h) :
    (l*(j-j/e) : ℕ) ≤ (a j).order := by
  classical
  have existsH : ∃ h, symbolSlice a j l h ≠ 0 := by
    refine ⟨(a j).order.toNat, fun eqn => (PowerSeries.coeff_order top) ?_⟩
    simpa [coeff_symbolSlice] using congrArg (fun p : K[X] => p.coeff j) eqn
  let h := Nat.find existsH
  have hp : symbolSlice a j l h ≠ 0 := Nat.find_spec existsH
  have below (t : ℕ) (ht : t<h) : symbolSlice a j l t = 0 := by
    by_contra ne
    exact ht.not_ge (Nat.find_min' existsH ne)
  obtain ⟨w,b,c,hb,hc,hw,hs⟩ := action h hp below
  have cost := affine_orbit_cost _ hp w b c hb hc e he hw hs
  have deg : (symbolSlice a j l h).natDegree ≤ j := natDegree_le_iff_coeff_eq_zero.mpr
    (fun i hi => by simp [coeff_symbolSlice,hi.not_ge])
  have bound : l*(j-j/e) ≤ h := by
    by_contra! small
    have mult : j/e+1 ≤ (symbolSlice a j l h).rootMultiplicity 0 := by
      rw [le_rootMultiplicity_iff hp,map_zero,sub_zero,X_pow_dvd_iff]
      intro i hi
      have hle := Nat.mul_le_mul_left l (show j-j/e ≤ j-i by omega)
      simp [coeff_symbolSlice,show ¬ l*(j-i) ≤ h by omega]
    have hu := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero he)).mpr (cost.trans deg)
    omega
  apply PowerSeries.nat_le_order
  intro i hi
  have eqn := congrArg (fun p : K[X] => p.coeff j) (below i (hi.trans_le bound))
  simpa [coeff_symbolSlice] using eqn

end CubicDescentBounds
