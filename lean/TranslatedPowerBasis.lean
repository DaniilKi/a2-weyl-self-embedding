import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Leading-symbol transfer for §5. The symbol laws, the two dimensions and
the commutative primitive quartic are inputs, to be instantiated for the Ore rings. -/
namespace RankTwo.PowerBasisTransfer
open scoped BigOperators
open Module

variable {F E k : Type*} [DivisionRing F] [Field E] [Field k] [Algebra k E]

/-- Only maximal-degree terms survive if their symbols do not cancel. -/
structure Symbol (F E : Type*) [DivisionRing F] [Field E] where
  lead : F →*₀ E
  topSum (x : Fin 4 → F) (hx : ∃ i, x i ≠ 0) :
    ∃ s : Finset (Fin 4), s.Nonempty ∧ (∀ i ∈ s, x i ≠ 0) ∧
      ((∑ i ∈ s, lead (x i)) ≠ 0 → lead (∑ i, x i) = ∑ i ∈ s, lead (x i))

variable {R : Type*} [DivisionRing R] [Module R F]

/-- Takes a scalar's symbol in the common commutative base field. Can be
used for either side; the right scalar ring is the opposite division ring. -/
structure ScalarSymbol (L : Symbol F E) (R k : Type*) [DivisionRing R] [Field k]
    [Module R F] [Algebra k E] where
  coeff : R →*₀ k
  map_smul (r : R) (x : F) : L.lead (r • x) = coeff r • L.lead x

private theorem topCoefficients (L : Symbol F E) (A : ScalarSymbol L R k)
    (x : Fin 4 → F) (hi : LinearIndependent k (fun i => L.lead (x i)))
    (c : Fin 4 → R) (hc : ∃ i, c i ≠ 0) :
    ∃ d : Fin 4 → k, (∃ i, d i ≠ 0) ∧ (∀ i, c i = 0 → d i = 0) ∧
      L.lead (∑ i, c i • x i) = ∑ i, d i • L.lead (x i) := by
  classical
  obtain ⟨j,hj⟩ := hc
  have hx : x j ≠ 0 := by
    intro he
    exact hi.ne_zero j (by simp [he])
  obtain ⟨s,hs,hmem,ht⟩ := L.topSum (fun i => c i • x i) ⟨j,smul_ne_zero hj hx⟩
  let d (i : Fin 4) : k := if i ∈ s then A.coeff (c i) else 0
  obtain ⟨i,his⟩ := hs
  have hci : c i ≠ 0 := fun h => hmem i his (by simp [h])
  have hd : d i ≠ 0 := by simpa [d,his] using (map_ne_zero A.coeff).2 hci
  have he : (∑ t, d t • L.lead (x t)) = ∑ t ∈ s, L.lead (c t • x t) := by
    simp [d, A.map_smul, ite_smul, Finset.sum_ite_mem]
  have hn : (∑ t, d t • L.lead (x t)) ≠ 0 :=
    fun h => hd ((Fintype.linearIndependent_iff.mp hi) d h i)
  refine ⟨d,⟨i,hd⟩,?_, (ht (he ▸ hn)).trans he.symm⟩
  intro t h
  simp [d,h]

private theorem liftIndependent (L : Symbol F E) (A : ScalarSymbol L R k)
    (x : Fin 4 → F) (hi : LinearIndependent k (fun i => L.lead (x i))) :
    LinearIndependent R x := by
  apply Fintype.linearIndependent_iff.mpr
  intro c he j
  by_contra hj
  obtain ⟨d,⟨i,hd⟩,_,h⟩ := topCoefficients L A x hi c ⟨j,hj⟩
  rw [he, map_zero] at h
  exact hd ((Fintype.linearIndependent_iff.mp hi) d h.symm i)

/-- Subtract the zeroth coordinate in the given right basis. -/
noncomputable def centered (b : Basis (Fin 4) R F) (u : F) : F := u - b.repr u 0 • b 0

/-- The concrete content of removing the constant coordinate: a nonzero
remainder has symbol outside the scalar field, even when the original symbol
lay inside that field. -/
theorem centered_symbol (L : Symbol F E) (A : ScalarSymbol L R k)
    (b : Basis (Fin 4) R F) (hb : LinearIndependent k (fun i => L.lead (b i)))
    (h0 : b 0 = 1) (u : F) (hu : centered b u ≠ 0) :
    L.lead (centered b u) ∉ Set.range (algebraMap k E) := by
  classical
  let c := b.repr (centered b u)
  have hc0 : c 0 = 0 := by simp [c,centered]
  have hc : ∃ i, c i ≠ 0 := by
    by_contra! ha
    apply hu
    exact (b.sum_repr _).symm.trans (show (∑ i, c i • b i) = 0 by simp [ha])
  obtain ⟨d,⟨j,hj⟩,hs,ht⟩ := topCoefficients L A b hb c hc
  have hsum : (∑ i, c i • b i) = centered b u := b.sum_repr _
  rw [hsum] at ht
  rintro ⟨a,ha⟩
  let single (i : Fin 4) : k := if i = 0 then a else 0
  have he : (∑ i, d i • L.lead (b i)) = ∑ i, single i • L.lead (b i) := by
    rw [← ht, ← ha]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp [single,h0,Algebra.smul_def]
    · intro i _ hi
      simp [single,hi]
    · simp
  have hjs := (Fintype.linearIndependent_iffₛ.mp hb) d single he j
  have hj0 : j ≠ 0 := fun h => hj (h ▸ hs 0 hc0)
  exact hj (by simpa [single,hj0] using hjs)

/-- One translation works simultaneously for the right and left power bases.
Take R to be Jᵐᵒᵖ and S to be J in the manuscript. -/
theorem translatedPowerBases {S : Type*} [DivisionRing S] [Module S F]
    (L : Symbol F E) (right : ScalarSymbol L R k) (left : ScalarSymbol L S k)
    (b : Basis (Fin 4) R F) (hb : LinearIndependent k (fun i => L.lead (b i)))
    (h0 : b 0 = 1) (dimL : Fintype.card (Fin 4) = finrank S F)
    (primitive : ∀ e : E, e ∉ Set.range (algebraMap k E) →
      LinearIndependent k (fun i : Fin 4 => e ^ (i : ℕ)))
    (u : F) (hu : centered b u ≠ 0) :
    ∃ (br : Basis (Fin 4) R F) (bl : Basis (Fin 4) S F),
      (∀ i, br i = centered b u ^ (i : ℕ)) ∧ (∀ i, bl i = br i) := by
  let x (i : Fin 4) := centered b u ^ (i : ℕ)
  have hind : LinearIndependent k (fun i => L.lead (x i)) := by
    simpa [x] using primitive _ (centered_symbol L right b hb h0 u hu)
  have dr : Fintype.card (Fin 4) = finrank R F := (finrank_eq_card_basis b).symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank (liftIndependent L right x hind) dr,
    basisOfLinearIndependentOfCardEqFinrank (liftIndependent L left x hind) dimL,
    fun i => by simp [x], fun i => by simp⟩

/-- A quartic field with no intermediate field supplies the power independence
used in the transfer theorem. -/
theorem primitiveQuartic [FiniteDimensional k E] (deg : finrank k E = 4)
    (simple : ∀ M : IntermediateField k E, M = ⊥ ∨ M = ⊤)
    (e : E) (he : e ∉ Set.range (algebraMap k E)) :
    LinearIndependent k (fun i : Fin 4 => e ^ (i : ℕ)) := by
  have mem := IntermediateField.mem_adjoin_simple_self k e
  have top : IntermediateField.adjoin k {e} = ⊤ :=
    (simple _).resolve_left (fun h => he (IntermediateField.mem_bot.mp (h ▸ mem)))
  have hd := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral e : IsIntegral k e)
  rw [top, IntermediateField.finrank_top', deg] at hd
  exact (linearIndependent_pow (K := k) e).comp (Fin.cast hd) (Fin.cast_injective hd)

/-- If a subring contains the coefficients and h, it contains every element
as soon as the powers of h are a right basis. Division closure is unnecessary. -/
theorem subring_eq_top_of_powerBasis (T : Subring F) (h : F) (hh : h ∈ T)
    (stable : ∀ (r : R) (x : F), x ∈ T → r • x ∈ T)
    (b : Basis (Fin 4) R F) (hb : ∀ i, b i = h ^ (i : ℕ)) : T = ⊤ := by
  apply top_unique
  intro x _
  rw [← b.sum_repr x]
  exact T.sum_mem (fun i _ => stable _ _ (hb i ▸ T.pow_mem hh _))

#print axioms translatedPowerBases
#print axioms primitiveQuartic
#print axioms subring_eq_top_of_powerBasis
end RankTwo.PowerBasisTransfer
