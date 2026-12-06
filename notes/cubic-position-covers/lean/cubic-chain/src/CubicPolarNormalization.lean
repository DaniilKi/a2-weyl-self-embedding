import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.FieldSimp

namespace CubicRamification
open PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

abbrev Meromorphic (K : Type*) [Field K] := FractionRing (PowerSeries K)
abbrev series (K : Type*) [Field K] := algebraMap (PowerSeries K) (Meromorphic K)
abbrev uniformizer (K : Type*) [Field K] := series K X

private theorem uniformizer_ne (K : Type*) [Field K] : uniformizer K ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries K) (Meromorphic K))).mpr X_ne_zero

def expandedField (K : Type*) [Field K] (e : ℕ) (he : e ≠ 0) : Subfield (Meromorphic K) :=
  Subfield.closure (Set.range ((series K).comp (expand e he).toRingHom))

omit [CharZero K] in
private theorem expanded_const (e : ℕ) (he : e ≠ 0) (x : K) :
    series K (C x) ∈ expandedField K e he :=
  Subfield.subset_closure ⟨C x,congrArg (series K) (expand_C e he x)⟩

omit [CharZero K] in
private theorem expanded_parameter (e : ℕ) (he : e ≠ 0) : uniformizer K^e ∈ expandedField K e he := by
  apply Subfield.subset_closure
  exact ⟨X,by change series K (expand e he X) = _; rw [expand_X,map_pow]⟩

omit [CharZero K] in
theorem finite_pole (H : Meromorphic K) :
    ∃ (l : ℕ) (f : PowerSeries K), H = series K f/(uniformizer K)^l := by
  obtain ⟨a,b,nb,rfl⟩ := IsFractionRing.div_surjective (PowerSeries K) H
  have nz := mem_nonZeroDivisors_iff_ne_zero.mp nb
  let u := b.divXPowOrder
  have un : constantCoeff u ≠ 0 := fun h => nz (constantCoeff_divXPowOrder_eq_zero_iff.mp h)
  have id : series K u * series K u⁻¹ = 1 := by rw [← map_mul,PowerSeries.mul_inv_cancel _ un,map_one]
  have decomp : series K b = uniformizer K^b.order.toNat * series K u := by
    rw [← map_pow,← map_mul,X_pow_order_mul_divXPowOrder]
  refine ⟨b.order.toNat,a*u⁻¹,?_⟩
  change series K a / series K b = _
  rw [decomp,map_mul]
  field_simp [uniformizer_ne K,(isUnit_iff_exists_inv.mpr ⟨_,id⟩).ne_zero]
  linear_combination -(series K a)*id

/-- Subtract a target Laurent form. The residual source form is regular,
or its leading pole has order m+1 with e not dividing m. -/
theorem normalize_polar_form (e : ℕ) (he : e ≠ 0) (H : Meromorphic K) :
    ∃ τ ∈ expandedField K e he,
      (∃ f, H-(e : Meromorphic K)*uniformizer K^(e-1)*τ = series K f) ∨
      ∃ (m : ℕ) (B : PowerSeries K), m ≠ 0 ∧ ¬e ∣ m ∧ constantCoeff B ≠ 0 ∧
        H-(e : Meromorphic K)*uniformizer K^(e-1)*τ = -series K B/uniformizer K^(m+1) := by
  let fK := (series K).comp (C (R := K))
  have inj : Function.Injective fK := (IsFractionRing.injective (PowerSeries K) (Meromorphic K)).comp C_injective
  let : CharZero (Meromorphic K) := charZero_of_injective_ringHom inj
  obtain ⟨l,f,rfl⟩ := finite_pole H
  induction l generalizing f with
  | zero => exact ⟨0,Subfield.zero_mem _,Or.inl ⟨f,by simp⟩⟩
  | succ n ih =>
    let z := uniformizer K
    let G := expandedField K e he
    let J := (e : Meromorphic K)*z^(e-1)
    let b := constantCoeff f
    let tail := PowerSeries.mk (fun i => coeff (i+1) f)
    have split : series K f/z^(n+1) = series K tail/z^n + series K (C b)/z^(n+1) := by
      have eqn := congrArg (series K) (eq_shift_mul_X_add_const f)
      change series K f=series K (tail*X+C b) at eqn
      rw [map_add,map_mul] at eqn
      rw [eqn,pow_succ]
      field_simp [z,uniformizer_ne K] <;> rfl
    by_cases moving : ¬e ∣ n ∧ b ≠ 0
    · refine ⟨0,G.zero_mem,Or.inr ⟨n,-f,fun h => moving.1 (h ▸ dvd_zero e),moving.1,?_,?_⟩⟩
      · simpa [b] using moving.2
      · simp
    obtain ⟨s,hs,res⟩ := ih tail
    have term : ∃ v ∈ G, series K (C b)/z^(n+1) = J*v := by
      by_cases hb : b=0
      · exact ⟨0,G.zero_mem,by simp [hb]⟩
      have div : e ∣ n := Classical.byContradiction (fun h => moving ⟨h,hb⟩)
      obtain ⟨k,rfl⟩ := div
      let v := series K (C b) / ((e : Meromorphic K)*(z^e)^(k+1))
      refine ⟨v,G.div_mem (expanded_const _ _ _) (G.mul_mem (natCast_mem G e) (G.pow_mem (expanded_parameter _ _) _)),?_⟩
      have en : (e : Meromorphic K) ≠ 0 := by exact_mod_cast he
      have zn : z ≠ 0 := uniformizer_ne K
      dsimp only [J,v]
      have exponent : e*(k+1)=e*k+1+(e-1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      rw [← pow_mul,exponent,pow_add]
      field_simp [zn,en]
      rw [pow_add,pow_succ z (e*k)]; ring
    obtain ⟨v,hv,ev⟩ := term
    refine ⟨s+v,G.add_mem hs hv,?_⟩
    change (∃ f', series K f/z^(n+1)-J*(s+v) = series K f') ∨
      ∃ m B, m ≠ 0 ∧ ¬e ∣ m ∧ constantCoeff B ≠ 0 ∧ series K f/z^(n+1)-J*(s+v) = -series K B/z^(m+1)
    have eqn : series K f/z^(n+1)-J*(s+v) = series K tail/z^n-J*s := by rw [split,ev,mul_add]; abel
    simpa only [eqn] using res

end
end CubicRamification

