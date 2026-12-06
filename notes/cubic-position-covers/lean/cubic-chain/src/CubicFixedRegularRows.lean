import CubicRegularFunctionAction
import CubicOrdinaryRotation

namespace CubicRamification
open AlgebraicAnalysis OreDivision OreAssociativity CubicScaledOre PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def row {n : ℕ} (a : Fin (n+1) → PowerSeries K) : NormalOre (regularDerivative K) :=
  ∑ j, normalCoefficient _ (a j)*(normalVariable _)^j.val

private theorem realized_row {n : ℕ} (a : Fin (n+1) → PowerSeries K) :
    regularRealization 0 (row a) = ∑ j, seriesEmbedding 0 (a j)*(localDerivative K 0)^j.val := by
  simp only [row,map_sum,map_mul,map_pow,regularRealization_coeff,regularRealization_variable]

private theorem functional_finite {n : ℕ} (a : Fin (n+1) → PowerSeries K) (f : PowerSeries K) :
    functionalAction (row a) f = FormalOperatorRows.act a f := by
  simp only [row,map_sum,map_mul,map_pow,LinearMap.sum_apply,FormalOperatorRows.act]
  apply Finset.sum_congr rfl
  intro j _
  rw [functionalAction,oreLift_coefficient,oreLift_variable,Module.End.mul_apply,Module.End.pow_apply]
  rfl

private theorem row_exists (P : NormalOre (regularDerivative K)) :
    ∃ (n : ℕ) (a : Fin (n+1) → PowerSeries K), P = row a := by
  obtain ⟨p,rfl⟩ := normalForm_surjective _ P
  refine ⟨p.natDegree,fun j => p.coeff j.val,?_⟩
  apply regularRealization_injective 0
  rw [realized_row,regularRealization,oreLift_normalForm,OreAmbient.eval,Polynomial.sum_over_range _ (by simp)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => _ * _ ^ i)]
  rfl

private theorem derivative_rescaled (w : K) (j : ℕ) (f : PowerSeries K) :
    derivative^[j] (rescale w f) = C (w^j)*rescale w (derivative^[j] f) := by
  ext n
  simp only [coeff_C_mul,coeff_iterate_derivative,coeff_rescale,pow_add]
  ring

theorem fixed_row_commutes {n : ℕ} (a : Fin (n+1) → PowerSeries K) (w : K) (hw : w ≠ 0)
    (fixed : localRotation 0 w hw 0 (regularRealization 0 (row a)) = regularRealization 0 (row a)) :
    ∀ f, rescale w (FormalOperatorRows.act a f) = FormalOperatorRows.act a (rescale w f) := by
  let b (j : Fin (n+1)) := rescale w (a j) * C ((w⁻¹)^j.val)
  have rotated : localRotation 0 w hw 0 (regularRealization 0 (row a)) = regularRealization 0 (row b) := by
    simp only [realized_row,map_sum,map_mul,map_pow,rotation_series,rotate_ordinary_derivative]
    apply Finset.sum_congr rfl
    intro j _
    rw [((derivative_commute_constant 0 w⁻¹).symm).mul_pow,← mul_assoc]
    simp only [b,map_mul,map_pow]
  have equal := regularRealization_injective 0 (rotated.symm.trans fixed)
  intro f
  rw [← functional_finite a (rescale w f),← equal,functional_finite]
  simp only [FormalOperatorRows.act,b,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [derivative_rescaled,mul_assoc,← mul_assoc (C _),← C.map_mul,← mul_pow,inv_mul_cancel₀ hw,one_pow,map_one,one_mul]

/-- Inside the actual local division ring, two regular operators fixed by
a nonidentity rotation cannot have unit commutator. -/
theorem fixed_regular_no_pair (w : K) (hw : w ≠ 0) (move : w ≠ 1)
    (P Q : LocalDivision K 0)
    (rp : P ∈ (regularRealization (K := K) 0).range)
    (rq : Q ∈ (regularRealization (K := K) 0).range)
    (fp : localRotation 0 w hw 0 P=P) (fq : localRotation 0 w hw 0 Q=Q) :
    Q*P-P*Q ≠ 1 := by
  obtain ⟨p,rfl⟩ := rp
  obtain ⟨q,rfl⟩ := rq
  obtain ⟨n,a,rfl⟩ := row_exists p
  obtain ⟨k,b,rfl⟩ := row_exists q
  intro unit
  have eqn : row b * row a - row a * row b = 1 := by
    apply regularRealization_injective 0
    simpa only [map_mul,map_sub,map_one] using unit
  apply CubicRotationTrace.rotation_no_regular_unit_commutator w move hw b a
    (fixed_row_commutes b w hw fq) (fixed_row_commutes a w hw fp)
  intro f
  have hit := congrArg (fun v : NormalOre (regularDerivative K) => functionalAction v f) eqn
  simp only [map_sub,map_mul,map_one,LinearMap.sub_apply,Module.End.mul_apply,Module.End.one_apply,
    functional_finite] at hit
  exact hit

end
end CubicRamification

