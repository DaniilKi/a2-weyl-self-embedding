import PlaneCentre
import RamifiedPrime
import Mathlib.RingTheory.PowerSeries.Inverse

namespace BirationalBridge
open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreDivision Polynomial
noncomputable section
variable {K R L : Type*} [Field K] [IsAlgClosed K] [CommRing R] [Field L]

/-- One regular physical pair, one prime, and only one central-denominator
witness. No inverse degree bound or characteristic-zero surjectivity lift. -/
theorem ramification_excludes_centre_witness (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    (δ : OreDivisionDerivation R) (Δ : OreDivisionDerivation L) (i : R →+* L)
    (compat : ∀ a, i (δ a) = Δ (i a)) (inj : Function.Injective i)
    {b : R} (bn : b≠0) (bad : ¬ IsUnit b) (twist : L)
    (f : Plane K →ₐ[K] Plane K) (fi : Function.Injective f)
    (jacUnit : IsUnit (jac (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1))))
    (chart : Plane K →+* NormalOre Δ)
    (mom : chart (MvPolynomial.X 1) = (normalForm Δ (monomial 1 (i b)⁻¹ + C twist))^p)
    (scalar : ∀ c : K, chart (MvPolynomial.C c) ∈ (extendRegular δ Δ i compat).range)
    (rows : Fin 2 → NormalOre δ)
    (outputs : ∀ j, chart (f (MvPolynomial.X j)) = (extendRegular δ Δ i compat (rows j))^p) :
    ¬ ∃ a v : Plane K, v ≠ 0 ∧ f a = f v * MvPolynomial.X 1 := by
  intro certificate
  obtain ⟨q,hq⟩ := keller_plane_mem f fi jacUnit _ certificate
  apply bad
  apply unit_jacobian_of_regular_power δ Δ i compat inj b bn twist p (Fact.out : p.Prime).pos
  rw [← mom, ← hq]
  clear hq
  change chart (f q) ∈ (extendRegular δ Δ i compat).range
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [show f (MvPolynomial.C c) = MvPolynomial.C c from f.commutes c]
    exact scalar c
  | add a b ha hb => simpa only [map_add] using Subring.add_mem _ ha hb
  | mul_X a j ih =>
    rw [map_mul,map_mul,outputs]
    let incl := extendRegular δ Δ i compat
    have hr : incl (rows j) ∈ incl.range := ⟨_,rfl⟩
    exact incl.range.mul_mem ih (incl.range.pow_mem hr p)

/-- For the tame power-series chart u=t^e, its actual Jacobian coefficient
is a nonzero nonunit whenever e is at least two and survives the prime. -/
theorem tame_chart_jacobian {k : Type*} [Field k] (e : ℕ) (he : 2≤e) (good : (e : k) ≠ 0) :
    let b := (PowerSeries.C (e : k)) * (PowerSeries.X : PowerSeries k)^(e-1)
    b≠0 ∧ ¬ IsUnit b := by
  intro b
  have pos : e-1≠0 := by omega
  refine ⟨mul_ne_zero (fun h => good (PowerSeries.C_injective (h.trans PowerSeries.C.map_zero.symm)))
    (pow_ne_zero _ PowerSeries.X_ne_zero),?_⟩
  intro h
  have hz := h.map (PowerSeries.constantCoeff : PowerSeries k →+* k)
  simp [b,pos] at hz

end
end BirationalBridge

#print axioms BirationalBridge.ramification_excludes_centre_witness
#print axioms BirationalBridge.tame_chart_jacobian
