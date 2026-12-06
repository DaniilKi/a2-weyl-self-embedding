import FlatCentre
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.Height
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace BirationalBridge
open MvPolynomial
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
abbrev Plane (K : Type*) [Field K] := MvPolynomial (Fin 2) K

def jac (F G : Plane K) : Plane K :=
  pderiv 0 F * pderiv 1 G - pderiv 1 F * pderiv 0 G

omit [IsAlgClosed K] in
/-- A plane map contracting a divisor to a point has Jacobian zero along it. -/
theorem dvd_jac_of_fibre {F G h : Plane K} {c d : K}
    (hF : h ∣ F-C c) (hG : h ∣ G-C d) : h ∣ jac F G := by
  obtain ⟨a,ha⟩ := hF
  obtain ⟨b,hb⟩ := hG
  rw [sub_eq_iff_eq_add] at ha hb
  rw [ha,hb,jac]
  simp only [map_add,pderiv_C,add_zero,pderiv_mul]
  refine ⟨h*(pderiv 0 a*pderiv 1 b-pderiv 1 a*pderiv 0 b) +
    a*(pderiv 0 h*pderiv 1 b-pderiv 1 h*pderiv 0 b) +
    b*(pderiv 1 h*pderiv 0 a-pderiv 0 h*pderiv 1 a),?_⟩
  ring

private theorem not_maximal_contract (f : Plane K →ₐ[K] Plane K)
    (hj : IsUnit (jac (f (X 0)) (f (X 1)))) {h : Plane K} (hn : ¬ IsUnit h) :
    ¬ (Ideal.comap f.toRingHom (Ideal.span {h})).IsMaximal := by
  intro hm
  obtain ⟨v,hv⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hm
  have atPoint (j : Fin 2) : h ∣ f (X j) - C (v j) := by
    have e : X j - C (v j) ∈ Ideal.comap f.toRingHom (Ideal.span {h}) := by
      rw [hv]
      intro w hw
      obtain rfl := Set.mem_singleton_iff.mp hw
      simp
    change f (X j - C (v j)) ∈ Ideal.span {h} at e
    rw [map_sub,show f (C (v j)) = C (v j) from f.commutes _, Ideal.mem_span_singleton] at e
    exact e
  exact hn (isUnit_of_dvd_unit (dvd_jac_of_fibre (atPoint 0) (atPoint 1)) hj)

omit [IsAlgClosed K] in
private theorem maximal_above_nonzero_prime {I J : Ideal (Plane K)} [I.IsPrime] [J.IsPrime]
    (nonzero : ⊥ < J) (lt : J < I) : I.IsMaximal := by
  have one := Ideal.height_add_one_le_of_lt_of_isPrime nonzero
  have two := Ideal.height_add_one_le_of_lt_of_isPrime lt
  rw [Ideal.height_bot,zero_add] at one
  have lower : (2 : ℕ∞) ≤ I.height := by
    calc (2 : ℕ∞) = 1+1 := by norm_num
         _ ≤ J.height+1 := add_le_add one le_rfl
         _ ≤ I.height := two
  have dim : ringKrullDim (Plane K) = 2 := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.card_fin]; rfl
  let : FiniteRingKrullDim (Plane K) := finiteRingKrullDim_iff_ne_bot_and_top.mpr (by rw [dim]; decide)
  apply Ideal.isMaximal_of_height_eq_ringKrullDim
  apply le_antisymm (Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top')
  rw [dim]
  exact WithBot.coe_le_coe.mpr lower

omit [IsAlgClosed K] in
private theorem maximal_above_curve {q : Plane K} (hq : Prime q)
    {I : Ideal (Plane K)} [I.IsPrime] (lt : Ideal.span {q} < I) : I.IsMaximal := by
  let J : Ideal (Plane K) := Ideal.span {q}
  let : J.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  apply maximal_above_nonzero_prime (J := J) _ lt
  apply bot_lt_iff_ne_bot.mpr
  intro h0
  have mem : q ∈ J := Ideal.subset_span (Set.mem_singleton _)
  rw [h0] at mem
  exact hq.ne_zero mem

/-- A unit Jacobian already gives injectivity, including in prime
characteristic. A nonzero kernel would put the inverse image of a divisor
of f(X₀) strictly above a nonzero prime, making that inverse image a point. -/
theorem keller_plane_injective (f : Plane K →ₐ[K] Plane K)
    (hj : IsUnit (jac (f (X 0)) (f (X 1)))) : Function.Injective f := by
  have nc (c : K) : f (X 0) ≠ C c := by
    intro e
    simp [e,jac] at hj
  have nonzero : f (X 0) ≠ 0 := by simpa using nc 0
  have nonunit : ¬ IsUnit (f (X 0)) := by
    intro u
    obtain ⟨c,_,e⟩ := isUnit_iff_eq_C_of_isReduced.mp u
    exact nc c e
  obtain ⟨h,hi,div⟩ := WfDvdMonoid.exists_irreducible_factor nonunit nonzero
  let H : Ideal (Plane K) := Ideal.span {h}
  let : H.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
  let I := Ideal.comap f.toRingHom H
  let J := RingHom.ker f.toRingHom
  let : J.IsPrime := RingHom.ker_isPrime f.toRingHom
  apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
  by_contra ne
  have le : J ≤ I := Ideal.comap_mono (bot_le : (⊥ : Ideal (Plane K)) ≤ H)
  have mx : X 0 ∈ I := Ideal.mem_span_singleton.mpr div
  have lt : J < I := lt_of_le_of_ne le (fun e => nonzero (show X 0 ∈ J from e ▸ mx))
  exact not_maximal_contract f hj hi.not_isUnit (maximal_above_nonzero_prime
    (J := J) (bot_lt_iff_ne_bot.mpr ne) lt)

/-- The birational plane-centre theorem without flatness, normality or ZMT
as assumptions. Valid over every algebraically closed field. -/
theorem keller_plane_mem (f : Plane K →ₐ[K] Plane K) (inj : Function.Injective f)
    (hj : IsUnit (jac (f (X 0)) (f (X 1))))
    (x : Plane K) (bir : ∃ a b, b≠0 ∧ f a = f b*x) : x ∈ f.range := by
  obtain ⟨a,b,bn,eqn⟩ := bir
  obtain ⟨u,v,c,rel,cu,cv⟩ := UniqueFactorizationMonoid.exists_reduced_factors' a b bn
  have cn : c≠0 := fun h => bn (by simpa [h] using cv.symm)
  have vn : v≠0 := fun h => bn (by simpa [h] using cv.symm)
  rw [← cu, ← cv, map_mul, map_mul,mul_assoc] at eqn
  have red := mul_left_cancel₀ (show f c ≠ 0 from fun h => cn (inj (h.trans f.map_zero.symm))) eqn
  have vu : IsUnit v := by
    by_contra nv
    obtain ⟨q,qi,qv⟩ := WfDvdMonoid.exists_irreducible_factor nv vn
    have fq : ¬IsUnit (f q) := by
      intro unit
      obtain ⟨d,du,he⟩ := isUnit_iff_eq_C_of_isReduced.mp unit
      have same : q = C d := inj (he.trans (f.commutes d).symm)
      exact qi.not_isUnit (same ▸ du.map C)
    have fqn : f q≠0 := fun h => qi.ne_zero (inj (h.trans f.map_zero.symm))
    obtain ⟨h,hi,hq⟩ := WfDvdMonoid.exists_irreducible_factor fq fqn
    let H : Ideal (Plane K) := Ideal.span {h}
    let : H.IsPrime := (Ideal.span_singleton_prime hi.ne_zero).mpr hi.prime
    let I := Ideal.comap f.toRingHom H
    have qmem : q ∈ I := Ideal.mem_span_singleton.mpr hq
    have umem : u ∈ I := Ideal.mem_span_singleton.mpr (red ▸
      dvd_mul_of_dvd_left (hq.trans (map_dvd f qv)) x)
    have incl : Ideal.span {q} ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr qmem
    have lt : Ideal.span {q} < I := lt_of_le_of_ne incl (by
      intro he
      have qu := Ideal.mem_span_singleton.mp (he ▸ umem)
      exact qi.not_isUnit (rel qu qv))
    exact not_maximal_contract f hj hi.not_isUnit (maximal_above_curve qi.prime lt)
  obtain ⟨e,he⟩ := vu
  refine ⟨(↑e⁻¹ : Plane K)*u,?_⟩
  change f ((↑e⁻¹ : Plane K)*u) = x
  rw [map_mul,red,← he,← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

theorem keller_plane_surjective (f : Plane K →ₐ[K] Plane K) (inj : Function.Injective f)
    (hj : IsUnit (jac (f (X 0)) (f (X 1))))
    (bir : ∀ x, ∃ a b, b≠0 ∧ f a = f b*x) : Function.Surjective f :=
  fun x => keller_plane_mem f inj hj x (bir x)

end
end BirationalBridge

#print axioms BirationalBridge.keller_plane_surjective
#print axioms BirationalBridge.keller_plane_mem
#print axioms BirationalBridge.keller_plane_injective
