import AlgebraicAnalysis.Weyl.Domain
import AlgebraicAnalysis.Weyl.Simplicity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace RankTwo

open AlgebraicAnalysis AlgebraicAnalysis.Weyl
open AlgebraicAnalysis.Weyl.Filtration AlgebraicAnalysis.Weyl.PBW

abbrev W := WeylAlg ℂ 2
noncomputable abbrev gen (i : Fin 2 ⊕ Fin 2) : W := freeWeylGenerator (Matrix.J (Fin 2) ℂ) i
noncomputable abbrev posX : W := gen (.inl 0)
noncomputable abbrev posQ : W := gen (.inl 1)
noncomputable abbrev momP : W := gen (.inr 0)
noncomputable abbrev momZ : W := gen (.inr 1)

noncomputable abbrev BF := BernsteinSymbol.filtration ℂ 2

section
variable {n : ℕ}
local notation "fil" => BernsteinSymbol.filtration ℂ n

theorem scalar_of_degree_zero {a : WeylAlg ℂ n} (ha : a ∈ (fil).F 0) :
    ∃ c : ℂ, a = algebraMap ℂ (WeylAlg ℂ n) c := by
  let L := presentedNormalFormLinearEquiv ℂ n
  have hs : (L a).totalDegree ≤ 0 := by
    apply Finset.sup_le
    intro m hm
    have h := (mem_presentedWeightPiece ℂ bernsteinWeight 0 a).mp ha m
      (MvPolynomial.mem_support_iff.mp hm)
    simpa [monomialWeight, bernsteinWeight] using h
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hs)
  refine ⟨(L a).coeff 0, L.injective ?_⟩
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  simpa [L, Algebra.smul_def] using hC

theorem factor_small {a b : WeylAlg ℂ n} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a*b ∈ (fil).F 1) :
    (∃ c : ℂ, a = algebraMap ℂ (WeylAlg ℂ n) c) ∨ (∃ c : ℂ, b = algebraMap ℂ (WeylAlg ℂ n) c) := by
  by_cases h : (fil).order ha = 0
  · exact Or.inl (scalar_of_degree_zero (h ▸ (fil).mem_order ha))
  by_cases k : (fil).order hb = 0
  · exact Or.inr (scalar_of_degree_zero (k ▸ (fil).mem_order hb))
  exfalso
  let S := BernsteinSymbol.symbol ℂ n
  have hne := mul_ne_zero (S.grAt_order_ne_zero ha) (S.grAt_order_ne_zero hb)
  rw [← S.grAt_mul ((fil).mem_order ha) ((fil).mem_order hb)] at hne
  apply hne
  apply (S.grAt_eq_zero_iff ((fil).mul_mem_add ((fil).mem_order ha) ((fil).mem_order hb))).mpr
  have he : (fil).order ha + (fil).order hb = ((fil).order ha + (fil).order hb - 1) + 1 := by omega
  rw [he, RingFiltration.below_succ]
  exact (fil).mono (show 1 ≤ (fil).order ha + (fil).order hb - 1 by omega) hab

theorem generator_small (i : PhaseVar n) : generator ℂ n i ∈ (fil).F 1 := by
  rw [show (fil).F 1 = presentedWeightPiece ℂ bernsteinWeight 1 from rfl,
    mem_presentedWeightPiece]
  intro m hm
  rw [presentedNormalFormLinearEquiv_generator] at hm
  by_cases h : m = Finsupp.single i 1
  · subst m; simp [monomialWeight, bernsteinWeight]
  · exact False.elim (hm (by simp [MvPolynomial.X, MvPolynomial.coeff_monomial, h, Ne.symm h]))

-- Applies to either generator of A₁, as well as to higher rank.
theorem not_onto_of_generator_factors
    (F : WeylAlg ℂ n →ₐ[ℂ] WeylAlg ℂ n) (i : PhaseVar n)
    {u v : WeylAlg ℂ n} (hu : ∀ c : ℂ, u ≠ algebraMap ℂ _ c)
    (hv : ∀ c : ℂ, v ≠ algebraMap ℂ _ c)
    (h : F (generator ℂ n i) = u * v) : ¬ Function.Surjective F := by
  haveI := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ n
  intro onto
  obtain ⟨a, rfl⟩ := onto u
  obtain ⟨b, rfl⟩ := onto v
  have hab : a * b = generator ℂ n i := F.toRingHom.injective (by simpa using h.symm)
  have ha : a ≠ 0 := fun e => hu 0 (by simp [e])
  have hb : b ≠ 0 := fun e => hv 0 (by simp [e])
  obtain ⟨c, e⟩ | ⟨c, e⟩ := factor_small ha hb (hab ▸ generator_small i)
  · exact hu c (by rw [e, F.commutes])
  · exact hv c (by rw [e, F.commutes])

end

theorem canonical_br (i j : Fin 2 ⊕ Fin 2) :
    gen i * gen j - gen j * gen i = algebraMap ℂ W (Matrix.J (Fin 2) ℂ i j) :=
  freeWeylGenerator_commutator _ _ _

theorem xp_rel : momP * posX - posX * momP = 1 := by
  rw [canonical_br]; norm_num [Matrix.J, Matrix.one_apply]
theorem zq_rel : momZ * posQ - posQ * momZ = 1 := by
  rw [canonical_br]; norm_num [Matrix.J, Matrix.one_apply]
theorem zx_rel : momZ * posX = posX * momZ := by
  apply sub_eq_zero.mp
  rw [canonical_br]; norm_num [Matrix.J, Matrix.one_apply]

theorem posX_not_scalar (c : ℂ) : posX ≠ algebraMap ℂ W c := by
  intro h
  have eq := xp_rel
  rw [h, (Algebra.commutes c momP), sub_self] at eq
  exact zero_ne_one eq

theorem second_factor_not_scalar (c : ℂ) : 2 - 3*posX*posQ ≠ algebraMap ℂ W c := by
  intro h
  have hx : posX ≠ 0 := by simpa using posX_not_scalar 0
  have htwo : (2:W) = 1+1 := by norm_num
  have hthree : (3:W) = 1+1+1 := by norm_num
  have hrel : momZ*posQ = posQ*momZ+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp zq_rel
  have e : momZ*(2-3*posX*posQ) - (2-3*posX*posQ)*momZ = -(3*posX) := by
    simp only [htwo, hthree, add_mul, mul_add, one_mul, mul_one, mul_sub, sub_mul]
    simp only [← mul_assoc, zx_rel]
    simp only [mul_assoc, hrel, mul_add, mul_one]
    abel
  rw [h, (Algebra.commutes c momZ), sub_self] at e
  have h3 : (3:W) ≠ 0 := by
    have t := (algebraMap ℂ W).injective.ne (by norm_num : (3:ℂ) ≠ 0)
    simpa only [map_ofNat, map_zero] using t
  exact (mul_ne_zero h3 hx) (neg_eq_zero.mp e.symm)

-- Bernstein degree gives an independent obstruction to surjectivity.
theorem missing_factor (F : W →ₐ[ℂ] W)
    (hR : F posX = posX * (2-3*posX*posQ)) :
    posX ∉ Set.range F ∨ 2-3*posX*posQ ∉ Set.range F := by
  haveI := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  have inj := F.toRingHom.injective
  by_contra! both
  obtain ⟨a,ha⟩ := both.1
  obtain ⟨b,hb⟩ := both.2
  have hab : a*b = posX := inj (by change F (a*b) = F posX; rw [map_mul, ha, hb, hR])
  have h0 : posX ≠ 0 := by simpa using posX_not_scalar 0
  have an : a ≠ 0 := fun h => h0 (by simpa [h] using hab.symm)
  have bn : b ≠ 0 := fun h => h0 (by simpa [h] using hab.symm)
  obtain ⟨c,h⟩ | ⟨c,h⟩ := factor_small an bn (by rw [hab]; exact generator_small (.inl 0))
  · exact posX_not_scalar c (by rw [← ha, h, AlgHom.commutes])
  · exact second_factor_not_scalar c (by rw [← hb, h, AlgHom.commutes])

theorem not_onto (F : W →ₐ[ℂ] W)
    (hR : F posX = posX * (2-3*posX*posQ)) : ¬Function.Surjective F := by
  intro onto
  rcases missing_factor F hR with h | h
  · exact h (onto _)
  · exact h (onto _)

end RankTwo
