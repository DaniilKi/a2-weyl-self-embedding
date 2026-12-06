import RankTwo

/-!
# The rank-two self-embedding is defined over Q (any characteristic-zero subfield of C)

Paper 01 (A proper self-embedding of the second Weyl algebra), Theorem (main), for the constant field
K = Q and, more generally, for every field K of characteristic zero that comes with a K-algebra
structure on C (that is, every subfield of C).

What is proved here (Lean, no new axiom): there is a K-algebra endomorphism `Φ_K` of the standard
second Weyl algebra `A_2(K)` that is injective and not surjective, and it is the restriction of the
complex endomorphism `RankTwo.phi`.

What is NOT modelled: the claims about the index of `Φ_K(F)` in `F = Frac A_2(K)` over K and the
iterates over K; these stay hand proofs over K.

Proof. The complex generators of `phi` are the elements `newR, newQ, newP, newZ`; each is a rational
(indeed Z[1/N]-) combination of words in `posX, posQ, momP, momZ`. Hence they lie in the image of
`psi : A_2(K) -> A_2(C)`. Pull the four elements back, check the Weyl relations in `A_2(K)` using that
`psi` is injective (simplicity), define `Φ_K`, and note `psi ∘ Φ_K = phi ∘ psi`.
Injectivity follows from that of `phi ∘ psi`. If `Φ_K` were onto, then `phi` would hit every generator of
`A_2(C)`, hence be onto, contradicting `RankTwo.not_onto`.
-/

open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Universal

namespace RankTwo.BaseChange
noncomputable section

variable (K : Type) [Field K] [CharZero K] [Algebra K ℂ]

-- The K-algebra structure on the complex Weyl algebra comes from the library (RingQuot of the free algebra).
instance towerW : IsScalarTower K ℂ W := by infer_instance

/-- The standard second Weyl algebra over K. -/
abbrev WK := WeylAlg K 2

abbrev genK (i : Fin 2 ⊕ Fin 2) : WK K := freeWeylGenerator (Matrix.J (Fin 2) K) i

theorem Jcast (i j : Fin 2 ⊕ Fin 2) :
    algebraMap K ℂ (Matrix.J (Fin 2) K i j) = Matrix.J (Fin 2) ℂ i j := by
  rcases i with i|i <;> rcases j with j|j <;>
    simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply]

theorem gen_comm (i j : Fin 2 ⊕ Fin 2) :
    ringCommutator (gen i) (gen j) = algebraMap K W (Matrix.J (Fin 2) K i j) := by
  rw [IsScalarTower.algebraMap_apply K ℂ W, Jcast]
  exact freeWeylGenerator_commutator _ _ _

/-- The inclusion `A_2(K) -> A_2(C)` sending generators to generators. -/
def psi : WK K →ₐ[K] W :=
  freeWeylLift (Matrix.J (Fin 2) K) (fun i => gen i) (gen_comm K)

@[simp] theorem psi_gen (i : Fin 2 ⊕ Fin 2) : psi K (genK K i) = gen i := by
  simp [psi]

theorem psi_injective : Function.Injective (psi K) := by
  haveI := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg K 2
  exact (psi K).toRingHom.injective

/-- The subalgebra of complex Weyl operators with coefficients in K. -/
abbrev S : Subalgebra K W := (psi K).range

theorem gen_mem (i : Fin 2 ⊕ Fin 2) : gen i ∈ S K := ⟨genK K i, psi_gen K i⟩

theorem x_mem : posX ∈ S K := gen_mem K _
theorem q_mem : posQ ∈ S K := gen_mem K _
theorem p_mem : momP ∈ S K := gen_mem K _
theorem z_mem : momZ ∈ S K := gen_mem K _

theorem coeffValue_mem (ts : Terms) : coeffValue source ts ∈ S K := by
  unfold coeffValue
  apply Subalgebra.list_sum_mem
  intro t ht
  obtain ⟨⟨i, j, c⟩, _, rfl⟩ := List.mem_map.mp ht
  exact Subalgebra.zsmul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (x_mem K) _)
    (Subalgebra.pow_mem _ (q_mem K) _)) c

theorem betaVal_mem : betaVal source ∈ S K := by
  unfold betaVal
  exact Subalgebra.add_mem _ (Subalgebra.add_mem _
    (Subalgebra.mul_mem _ (coeffValue_mem K _) (p_mem K))
    (Subalgebra.mul_mem _ (coeffValue_mem K _) (z_mem K))) (coeffValue_mem K _)

theorem twiceD0Val_mem : twiceD0Val source ∈ S K := by
  unfold twiceD0Val
  exact Subalgebra.add_mem _
    (Subalgebra.mul_mem _ (coeffValue_mem K _) (p_mem K))
    (Subalgebra.mul_mem _ (coeffValue_mem K _) (z_mem K))

theorem operatorValue_mem (cs : List Terms) : operatorValue source cs ∈ S K := by
  induction cs with
  | nil => exact Subalgebra.zero_mem _
  | cons c cs ih =>
    exact Subalgebra.add_mem _ (coeffValue_mem K c) (Subalgebra.mul_mem _ ih (betaVal_mem K))

/-- Multiplication by the inverse of a nonzero integer stays in `S K`. -/
theorem inv_int_smul_mem (n : Int) (w : W) (hw : w ∈ S K) : (n : ℂ)⁻¹ • w ∈ S K := by
  have h : (n : ℂ)⁻¹ = algebraMap K ℂ ((n : K)⁻¹) := by simp
  rw [h, algebraMap_smul]
  exact Subalgebra.smul_mem _ hw _

theorem newR_mem : newR ∈ S K := coeffValue_mem K _
theorem newQ_mem : newQ ∈ S K := by
  unfold newQ
  exact inv_int_smul_mem K denT _ (operatorValue_mem K _)
theorem newZ_mem : newZ ∈ S K := by
  unfold newZ
  exact inv_int_smul_mem K denS _ (operatorValue_mem K _)
theorem dVal_mem_aux (cs : List Terms) (n : ℤ) :
    operatorValue source cs + n • twiceD0Val source ∈ S K :=
  Subalgebra.add_mem _ (operatorValue_mem K cs) (Subalgebra.zsmul_mem _ (twiceD0Val_mem K) n)

theorem dVal_eq (s : Frame W) : dVal s = operatorValue s opL + (denL / 2) • twiceD0Val s := by
  simp only [dVal]

theorem dVal_mem : dVal source ∈ S K := by
  rw [dVal_eq]
  exact dVal_mem_aux K opL (denL / 2)

theorem newP_mem : newP ∈ S K := by
  unfold newP
  exact inv_int_smul_mem K denL _ (dVal_mem K)

theorem phi_gen_mem (i : Fin 2 ⊕ Fin 2) : phi (gen i) ∈ S K := by
  rw [phi, freeWeylLift_generator]
  rcases i with i | i <;> fin_cases i
  · exact newR_mem K
  · exact newQ_mem K
  · exact newP_mem K
  · exact newZ_mem K

/-- Chosen K-rational preimages of the four complex generators of `phi`. -/
def pre (i : Fin 2 ⊕ Fin 2) : WK K := Classical.choose (phi_gen_mem K i)

theorem psi_pre (i : Fin 2 ⊕ Fin 2) : psi K (pre K i) = phi (gen i) :=
  Classical.choose_spec (phi_gen_mem K i)

theorem pre_comm (i j : Fin 2 ⊕ Fin 2) :
    ringCommutator (pre K i) (pre K j) = algebraMap K (WK K) (Matrix.J (Fin 2) K i j) := by
  apply psi_injective K
  rw [AlgHom.commutes, ringCommutator_apply, map_sub, map_mul, map_mul, psi_pre, psi_pre,
    ← ringCommutator_apply]
  have h := congrArg phi (freeWeylGenerator_commutator (Matrix.J (Fin 2) ℂ) i j)
  rw [AlgHom.commutes] at h
  rw [IsScalarTower.algebraMap_apply K ℂ W, Jcast]
  simpa only [ringCommutator_apply, map_sub, map_mul] using h

/-- The rational form of the complex endomorphism. -/
def PhiK : WK K →ₐ[K] WK K := freeWeylLift (Matrix.J (Fin 2) K) (pre K) (pre_comm K)

theorem psi_PhiK : (psi K).comp (PhiK K) = ((phi).restrictScalars K).comp (psi K) := by
  apply freeWeyl_algHom_ext
  intro i
  simp [PhiK, psi_pre]

theorem psi_PhiK_apply (a : WK K) : psi K (PhiK K a) = phi (psi K a) :=
  congrArg (fun f => f a) (psi_PhiK K)

theorem PhiK_injective : Function.Injective (PhiK K) := by
  haveI := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  have hphi : Function.Injective phi := phi.toRingHom.injective
  intro a b h
  apply psi_injective K
  apply hphi
  rw [← psi_PhiK_apply, ← psi_PhiK_apply, h]

/-- A subalgebra of the complex Weyl algebra containing the four generators is everything. -/
theorem all_mem (T : Subalgebra ℂ W) (h : ∀ i, gen i ∈ T) (w : W) : w ∈ T := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (freeWeylRelation (Matrix.J (Fin 2) ℂ)) w
  induction a using FreeAlgebra.induction with
  | grade0 r => simpa using T.algebraMap_mem r
  | grade1 x => exact h x
  | mul a b ha hb => rw [map_mul]; exact T.mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact T.add_mem ha hb

theorem PhiK_not_surjective : ¬ Function.Surjective (PhiK K) := by
  haveI := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  intro hs
  apply RankTwo.not_onto phi phi_x
  intro w
  have : w ∈ phi.range := by
    apply all_mem phi.range _ w
    intro i
    obtain ⟨v, hv⟩ := hs (genK K i)
    refine ⟨psi K v, ?_⟩
    change phi (psi K v) = gen i
    rw [← psi_PhiK_apply, hv, psi_gen]
  exact this

/-- **Paper 01, main theorem, constants K (every subfield of C, in particular Q).** -/
theorem rankTwoCounterexample_field :
    ∃ F : WeylAlg K 2 →ₐ[K] WeylAlg K 2, Function.Injective F ∧ ¬ Function.Surjective F :=
  ⟨PhiK K, PhiK_injective K, PhiK_not_surjective K⟩

/-- The case of rational coefficients. -/
theorem rankTwoCounterexample_rat :
    ∃ F : WeylAlg ℚ 2 →ₐ[ℚ] WeylAlg ℚ 2, Function.Injective F ∧ ¬ Function.Surjective F :=
  rankTwoCounterexample_field ℚ

end
end RankTwo.BaseChange

#print axioms RankTwo.BaseChange.rankTwoCounterexample_field
#print axioms RankTwo.BaseChange.rankTwoCounterexample_rat
