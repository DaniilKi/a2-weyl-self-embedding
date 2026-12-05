import RankTwo
import Mathlib.LinearAlgebra.Trace

namespace RankTwo
noncomputable section

/-- Left multiplication by an image element descends to the vector-space quotient. -/
private def imageAction (F : W →ₐ[ℂ] W) (a : W) :
    Module.End ℂ (W ⧸ F.range.toSubmodule) :=
  F.range.toSubmodule.mapQ F.range.toSubmodule (Algebra.lmul ℂ W (F a)) (by
    intro x hx
    obtain ⟨b, rfl⟩ := hx
    exact ⟨a*b, map_mul F a b⟩)

/-- Any proper image of this Weyl algebra has infinite complex codimension. -/
theorem infiniteCodimension (F : W →ₐ[ℂ] W) (proper : ¬ Function.Surjective F) :
    ¬ Module.Finite ℂ (W ⧸ F.range.toSubmodule) := by
  classical
  intro hfinite
  let V := W ⧸ F.range.toSubmodule
  let : Module.Finite ℂ V := hfinite
  obtain ⟨w, hw⟩ := not_forall.mp proper
  have : Nontrivial V := by
    refine ⟨⟨Submodule.Quotient.mk w, 0, ?_⟩⟩
    intro he
    exact hw ((Submodule.Quotient.mk_eq_zero _).mp he)
  let P := imageAction F momP
  let X := imageAction F posX
  have rel : P*X-X*P = 1 := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := F.range.toSubmodule.mkQ_surjective v
    change F.range.toSubmodule.mkQ (F momP*(F posX*x)) -
      F.range.toSubmodule.mkQ (F posX*(F momP*x)) = F.range.toSubmodule.mkQ x
    have h := congrArg (fun u : W => F u * x) xp_rel
    simp only [map_sub, map_mul, sub_mul, mul_assoc, map_one, one_mul] at h
    simpa only [map_sub] using congrArg (F.range.toSubmodule.mkQ) h
  have h := congrArg (LinearMap.trace ℂ V) rel
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, LinearMap.trace_one] at h
  exact (Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne') h.symm

theorem phiInfiniteCodimension : ¬ Module.Finite ℂ (W ⧸ phi.range.toSubmodule) :=
  infiniteCodimension phi (not_onto phi phi_x)

/-- Transport the quotient by the first image along any linear equivalence. -/
theorem transportedInfiniteCodimension {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : W ≃ₗ[ℂ] V) : ¬ Module.Finite ℂ (V ⧸ phi.range.toSubmodule.map e.toLinearMap) := by
  let q := Submodule.Quotient.equiv phi.range.toSubmodule _ e rfl
  intro h
  exact phiInfiniteCodimension (Module.Finite.of_surjective q.symm.toLinearMap q.symm.surjective)

noncomputable def iterateEquiv (n : ℕ) : W ≃ₗ[ℂ] (LinearMap.range (phi ^ n).toLinearMap) := by
  have := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  exact LinearEquiv.ofInjective (phi ^ n).toLinearMap (phi ^ n).toRingHom.injective

/-- The transported subspace consists precisely of next-iterate image elements. -/
theorem nextImage (n : ℕ) (y : (LinearMap.range (phi ^ n).toLinearMap)) :
    y ∈ phi.range.toSubmodule.map (iterateEquiv n).toLinearMap ↔
    ∃ a : W, (phi ^ n) (phi a) = y.val := by
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,h⟩
    exact ⟨phi a,⟨a,rfl⟩,Subtype.ext h⟩

/-- Present the quotient of consecutive images in the coordinates of the
injective parametrization by the nth power. -/
theorem successiveInfiniteCodimension (n : ℕ) :
    ¬ Module.Finite ℂ (W ⧸
      (((phi ^ n).comp phi).range.toSubmodule.comap (phi ^ n).toLinearMap)) := by
  have := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  have inj := (phi ^ n).toRingHom.injective
  have eq : ((phi ^ n).comp phi).range.toSubmodule.comap (phi ^ n).toLinearMap =
      phi.range.toSubmodule := by
    ext a
    constructor
    · rintro ⟨b,hb⟩
      exact ⟨b,inj hb⟩
    · rintro ⟨b,rfl⟩
      exact ⟨b,rfl⟩
  rw [eq]
  exact phiInfiniteCodimension

#print axioms phiInfiniteCodimension
#print axioms successiveInfiniteCodimension
end
end RankTwo
