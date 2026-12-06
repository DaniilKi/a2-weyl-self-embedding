import CubicPrincipalPullback
import CubicGermOrder

namespace CubicScaledOre
open PowerSeries CubicPrincipalCoefficient
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem scalar_in_target (m e : ℕ) (he : e ≠ 0) (w : K) (hw : w^e=1) (B : PowerSeries K) :
    targetScalars (K := K) m e he ≤ targetField m e w B := by
  apply Subfield.closure_le.mpr
  rintro _ ⟨f,rfl⟩
  exact target_series_mem m e he w hw B f

theorem regular_target_series (m e : ℕ) (he : e ≠ 0) (w : K) (root : IsPrimitiveRoot w e)
    (f : PowerSeries K) (target : seriesEmbedding m f ∈ targetScalars m e he) :
    ∃ p : PowerSeries K, expand e he p = f := by
  have hw : w ≠ 0 := by intro h; have eqn := root.pow_eq_one; rw [h,zero_pow he] at eqn; exact zero_ne_one eqn
  have eqn := targetField_fixed m e w hw root.pow_eq_one 0 (scalar_in_target m e he w root.pow_eq_one 0 target)
  change localRotation m w hw 0 (seriesEmbedding m f) = seriesEmbedding m f at eqn
  rw [rotation_series] at eqn
  have fixed := seriesEmbedding_injective m eqn
  refine ⟨PowerSeries.mk (fun n => coeff (e*n) f),?_⟩
  ext n
  by_cases h : e ∣ n
  · obtain ⟨k,rfl⟩ := h
    rw [coeff_expand_mul,coeff_mk]
  · rw [coeff_expand_of_not_dvd _ _ _ h]
    by_contra! nonzero
    have H := congrArg (coeff (R := K) n) fixed
    rw [coeff_rescale] at H
    exact h (root.dvd_of_pow_eq_one n (mul_right_cancel₀ nonzero.symm (H.trans (one_mul _).symm)))

private theorem coefficient_commutes (m e : ℕ) (he : e ≠ 0) (f : LocalDivision K m)
    (mem : f ∈ targetScalars m e he) : Commute f (localCoordinate K m^e) := by
  induction mem using Subfield.closure_induction with
  | mem f hf =>
    obtain ⟨b,rfl⟩ := hf
    change Commute (seriesEmbedding m (expand e he b)) ((seriesEmbedding m X)^e)
    rw [← map_pow]
    exact (Commute.all _ _).map _
  | one => exact Commute.one_left _
  | add _ _ _ _ ih jh => exact ih.add_left jh
  | mul _ _ _ _ ih jh => exact ih.mul_left jh
  | neg _ _ ih => exact ih.neg_left
  | inv _ _ ih => exact ih.inv_left₀

/-- Source regularity determines the target order and forces regularity of its
principal coefficient, even if every target coefficient was given as a fraction. -/
theorem finite_irregular_cost (m e j k : ℕ) (hm : m ≠ 0) (he : e ≠ 0)
    (w : K) (root : IsPrimitiveRoot w e) (prime : Nat.Prime e) (moving : ¬ e ∣ m)
    (B : PowerSeries K) (pole : constantCoeff B ≠ 0)
    (a : ℕ → PowerSeries K) (b : ℕ → LocalDivision K m) (atop : a j ≠ 0) (btop : b k ≠ 0)
    (scalars : ∀ i, b i ∈ targetScalars m e he)
    (eqn : localOperator m a j = ∑ i ∈ Finset.range (k+1), b i*(targetDerivative m e B)^i) :
    j=k ∧ ∃ p : PowerSeries K, b k = seriesEmbedding m (expand e he p) ∧
      (e=2 → j ≤ p.order.toNat) ∧ (e=3 → 10*j ≤ 9*p.order.toNat) := by
  let emb := seriesEmbedding (K := K) m
  let : CharZero (LocalDivision K m) := charZero_of_injective_ringHom (f := emb.comp (C (R := K)))
    ((seriesEmbedding_injective m).comp C_injective)
  let c : PowerSeries K := C (e : K)*X^(e-1)
  have nc : c ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ C_injective).mpr (by exact_mod_cast he)) (pow_ne_zero _ X_ne_zero)
  let u := localCoordinate K m^e
  have hu : emb (X^e) = u := map_pow _ _ _
  have v := localDerivative_on_series m (X^e : PowerSeries K)
  have deriv : derivative (X^e : PowerSeries K) = c := by rw [derivative_pow,derivative_X,mul_one]; simp [c]
  change bracket (emb (X^e)) _ = emb _ at v
  rw [hu,deriv] at v
  have comm (f : PowerSeries K) : Commute (emb f) u := hu ▸ (Commute.all f (X^e)).map emb
  obtain ⟨jk,top⟩ := compare_orders u _ _ (emb c) v (target_unit_bracket m e he B)
    (comm c) ((map_ne_zero_iff _ (seriesEmbedding_injective m)).mpr nc)
    (fun i => emb (a i)) b (fun i => comm _) (fun i => coefficient_commutes m e he _ (scalars i))
    j k ((map_ne_zero_iff _ (seriesEmbedding_injective m)).mpr atop) btop eqn
  subst k
  rw [← emb.map_pow,← emb.map_mul] at top
  obtain ⟨p,hp⟩ := regular_target_series m e he w root (a j*c^j) (top.symm ▸ scalars j)
  have rep : b j = emb (expand e he p) := by rw [hp,top]
  exact ⟨rfl,p,rep,irreg_double_triple_cost a j m e hm he atop w root prime moving B pole b p scalars rep eqn⟩

/-- Source regularity determines the target order and forces regularity of its
principal coefficient, for any momentum in the irregular target field with unit coordinate bracket. -/
theorem finite_shifted_cost (m e j k : ℕ) (hm : m ≠ 0) (he : e ≠ 0)
    (w : K) (root : IsPrimitiveRoot w e) (prime : Nat.Prime e) (moving : ¬ e ∣ m)
    (B : PowerSeries K) (pole : constantCoeff B ≠ 0)
    (W : LocalDivision K m) (member : W ∈ targetField m e w B)
    (unitW : bracket (localCoordinate K m^e) W = 1)
    (a : ℕ → PowerSeries K) (b : ℕ → LocalDivision K m) (atop : a j ≠ 0) (btop : b k ≠ 0)
    (scalars : ∀ i, b i ∈ targetScalars m e he)
    (eqn : localOperator m a j = ∑ i ∈ Finset.range (k+1), b i*W^i) :
    j=k ∧ ∃ p : PowerSeries K, b k = seriesEmbedding m (expand e he p) ∧
      (e=2 → j ≤ p.order.toNat) ∧ (e=3 → 10*j ≤ 9*p.order.toNat) := by
  let emb := seriesEmbedding (K := K) m
  let : CharZero (LocalDivision K m) := charZero_of_injective_ringHom (f := emb.comp (C (R := K)))
    ((seriesEmbedding_injective m).comp C_injective)
  let c : PowerSeries K := C (e : K)*X^(e-1)
  have nc : c ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ C_injective).mpr (by exact_mod_cast he)) (pow_ne_zero _ X_ne_zero)
  let u := localCoordinate K m^e
  have hu : emb (X^e) = u := map_pow _ _ _
  have v := localDerivative_on_series m (X^e : PowerSeries K)
  have deriv : derivative (X^e : PowerSeries K) = c := by rw [derivative_pow,derivative_X,mul_one]; simp [c]
  change bracket (emb (X^e)) _ = emb _ at v
  rw [hu,deriv] at v
  have comm (f : PowerSeries K) : Commute (emb f) u := hu ▸ (Commute.all f (X^e)).map emb
  obtain ⟨jk,top⟩ := compare_orders u _ _ (emb c) v unitW
    (comm c) ((map_ne_zero_iff _ (seriesEmbedding_injective m)).mpr nc)
    (fun i => emb (a i)) b (fun i => comm _) (fun i => coefficient_commutes m e he _ (scalars i))
    j k ((map_ne_zero_iff _ (seriesEmbedding_injective m)).mpr atop) btop eqn
  subst k
  rw [← emb.map_pow,← emb.map_mul] at top
  obtain ⟨p,hp⟩ := regular_target_series m e he w root (a j*c^j) (top.symm ▸ scalars j)
  have rep : b j = emb (expand e he p) := by rw [hp,top]
  have mem : localOperator m a j ∈ targetField m e w B := by
    rw [eqn]
    apply Subfield.sum_mem
    intro i _
    exact Subfield.mul_mem _ (scalar_in_target m e he w root.pow_eq_one B (scalars i)) (Subfield.pow_mem _ member _)
  have hw : w ≠ 0 := by intro h; have h1 := root.pow_eq_one; rw [h,zero_pow he] at h1; exact zero_ne_one h1
  have lower := target_field_leading_order a j m e hm he atop w hw root.pow_eq_one
    (root.pow_of_coprime m (prime.coprime_iff_not_dvd.mpr moving).symm) B pole mem
  have pull : a j*(C (e:K)*X^(e-1))^j = expand e he p := hp.symm
  have scalar : (e : K) ≠ 0 := by exact_mod_cast he
  have pn : p ≠ 0 := by
    intro h
    rw [h,map_zero] at pull
    exact mul_ne_zero atop (pow_ne_zero _ (mul_ne_zero (by simpa only [ne_eq,map_eq_zero_iff C C_injective] using scalar : C (e:K) ≠ 0) (pow_ne_zero _ X_ne_zero))) pull
  have cz : (C (e:K)).order = 0 := by
    by_contra! hn
    exact scalar (by simpa using order_ne_zero_iff_constCoeff_eq_zero.mp hn)
  have orders := congrArg PowerSeries.order pull
  rw [order_mul,order_pow,order_mul,cz,zero_add,order_X_pow,order_expand,
      ← coe_toNat_order atop,← coe_toNat_order pn,nsmul_eq_mul,nsmul_eq_mul] at orders
  have equality : (a j).order.toNat+j*(e-1) = e*p.order.toNat := by exact_mod_cast orders
  have estimate : (m+1)*(j-j/e) ≤ (a j).order.toNat := by
    rw [← coe_toNat_order atop] at lower
    exact_mod_cast lower
  have cost : (e-1)*j + (m+1)*(j-j/e) ≤ e*p.order.toNat := by
    rw [← equality,Nat.mul_comm (e-1) j,Nat.add_comm]
    exact Nat.add_le_add_right estimate _
  refine ⟨rfl,p,rep,?_,?_⟩
  · rintro rfl
    exact CubicDescentBounds.double_point_zeros j (m+1) _ (by omega) (by simpa using cost)
  · rintro rfl
    exact CubicDescentBounds.triple_point_zeros j (m+1) _ (by omega) (by simpa using cost)

theorem translated_momentum (m e : ℕ) (he : e ≠ 0) (w : K) (root : w^e=1)
    (B : PowerSeries K) (t : LocalDivision K m) (ht : t ∈ targetScalars m e he) :
    targetDerivative m e B + t ∈ targetField m e w B ∧
    bracket (localCoordinate K m^e) (targetDerivative m e B + t) = 1 := by
  constructor
  · exact Subfield.add_mem _ (Subfield.subset_closure (Set.mem_insert _ _))
      (scalar_in_target m e he w root B ht)
  · rw [map_add,target_unit_bracket m e he B,
        show bracket (localCoordinate K m^e) t = 0 from
          sub_eq_zero.mpr (coefficient_commutes m e he t ht).eq,add_zero]

end
end CubicScaledOre
