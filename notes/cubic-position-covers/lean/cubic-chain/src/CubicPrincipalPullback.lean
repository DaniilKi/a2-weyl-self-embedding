import CubicLocalRotation
import CubicPrincipalCoefficient
import Mathlib.Algebra.CharP.Algebra

namespace CubicScaledOre
open AlgebraicAnalysis.OreAssociativity PowerSeries CubicPrincipalCoefficient
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem constants_injective (m : ℕ) :
    Function.Injective ((seriesEmbedding m).comp (C (R := K))) :=
  (seriesEmbedding_injective m).comp C_injective

private instance localCharZero (m : ℕ) : CharZero (LocalDivision K m) :=
  charZero_of_injective_ringHom (constants_injective m)

omit [CharZero K] in
private theorem scalar_bracket (m : ℕ) (f g : PowerSeries K) :
    bracket (seriesEmbedding m f) (seriesEmbedding m g) = 0 :=
  sub_eq_zero.mpr ((Commute.all g f).map (seriesEmbedding m)).eq

omit [CharZero K] in
private theorem bracket_left (u a t : LocalDivision K m) (h : Commute a u) :
    bracket u (a*t) = a*bracket u t := by
  change a*t*u-u*(a*t) = a*(t*u-u*t)
  rw [mul_sub,mul_assoc,← mul_assoc u,← h.eq,mul_assoc]

omit [CharZero K] in
private theorem momentum_bracket (m : ℕ) (f : PowerSeries K) :
    bracket (seriesEmbedding m f) (includeRegular m (Z K m)) =
      seriesEmbedding m (X^(m+1)*derivative f) := by
  have comm := congrArg (includeRegular m) (normalVariable_mul_coefficient (scaled K m) f)
  simp only [(includeRegular m).map_mul,(includeRegular m).map_add] at comm
  change includeRegular m (Z K m)*seriesEmbedding m f-seriesEmbedding m f*includeRegular m (Z K m) = _
  exact sub_eq_iff_eq_add.mpr (comm.trans (add_comm _ _))

omit [CharZero K] in
theorem localDerivative_on_series (m : ℕ) (f : PowerSeries K) :
    bracket (seriesEmbedding m f) (localDerivative K m) = seriesEmbedding m (derivative f) := by
  have h := momentum_bracket m f
  have commute := (Commute.all (X^(m+1)) f).map (seriesEmbedding m)
  rw [map_pow] at commute
  change Commute (localCoordinate K m^(m+1)) (seriesEmbedding m f) at commute
  rw [momentum_eq,bracket_left _ _ _ commute,map_mul,map_pow] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (localCoordinate_ne_zero m)) h

omit [CharZero K] in
private theorem derivative_power_value (e : ℕ) :
    derivative (X^e : PowerSeries K) = C (e : K)*X^(e-1) := by
  rw [derivative_pow,derivative_X,mul_one,map_natCast]

theorem target_unit_bracket (m e : ℕ) (he : e ≠ 0) (B : PowerSeries K) :
    bracket (localCoordinate K m ^ e) (targetDerivative m e B) = 1 := by
  let z := localCoordinate K m
  let u := z^e
  let t := includeRegular m (Z K m)
  have hb : Commute (seriesEmbedding m B) u := by
    change Commute (seriesEmbedding m B) ((seriesEmbedding m X)^e)
    rw [← (seriesEmbedding m).map_pow X e]
    exact (Commute.all B (X^e)).map (seriesEmbedding m)
  have shift : bracket u (t-seriesEmbedding m B) = bracket u t := by
    rw [map_sub,show bracket u (seriesEmbedding m B) = 0 from sub_eq_zero.mpr hb.eq,sub_zero]
  have deriv := momentum_bracket m (X^e : PowerSeries K)
  rw [derivative_power_value] at deriv
  have expo : (m+1)+(e-1) = m+e := by omega
  have H : (X^(m+1) * (C (e:K)*X^(e-1)) : PowerSeries K) = C (e:K)*X^(m+e) := by
    rw [mul_left_comm,← pow_add,expo]
  rw [H,map_mul,map_pow,map_pow,map_natCast,map_natCast] at deriv
  change bracket u t = (e : LocalDivision K m)*z^(m+e) at deriv
  change bracket u ((e : LocalDivision K m)⁻¹ * ((z^(m+e))⁻¹ * (t-seriesEmbedding m B))) = 1
  rw [bracket_left _ _ _ (Nat.commute_cast u e).symm.inv_left₀,
      bracket_left _ _ _ ((Commute.refl z).pow_pow (m+e) e).inv_left₀,shift,deriv]
  rw [← ((Nat.commute_cast (z^(m+e)) e).eq),inv_mul_cancel_left₀ (pow_ne_zero _ (localCoordinate_ne_zero m)),
      inv_mul_cancel₀ (by exact_mod_cast he)]

/-- Comparing two finite normal expressions by j iterated commutators gives
the principal tensor pullback formula, including the ramification factor. -/
theorem principal_pullback (m e j : ℕ) (he : e ≠ 0) (B : PowerSeries K)
    (a : ℕ → PowerSeries K) (b : ℕ → LocalDivision K m) (p : PowerSeries K)
    (coefficients : ∀ i, Commute (b i) (localCoordinate K m ^ e))
    (top : b j = seriesEmbedding m (expand e he p))
    (eqn : localOperator m a j = ∑ i ∈ Finset.range (j+1), b i*(targetDerivative m e B)^i) :
    a j * (C (e : K)*X^(e-1))^j = expand e he p := by
  let u := localCoordinate K m ^ e
  let c : PowerSeries K := C (e:K)*X^(e-1)
  have su : seriesEmbedding m (X^e) = u := map_pow _ _ _
  have d := localDerivative_on_series m (X^e : PowerSeries K)
  rw [su,derivative_power_value] at d
  have test := congrArg (diff u j) eqn
  unfold localOperator at test
  rw [principal u _ (seriesEmbedding m c) d (su ▸ scalar_bracket m (X^e) c) _
      (fun i => su ▸ scalar_bracket m (X^e) (a i)),principal u _ 1 (target_unit_bracket m e he B)
      (by change 1*u-u*1=0; simp) b (fun i => sub_eq_zero.mpr (coefficients i).eq),top] at test
  have rearrange (F G : LocalDivision K m) :
      F*(j.factorial • G) = (F*G)*(j.factorial : LocalDivision K m) := by
    rw [nsmul_eq_mul,← (Nat.commute_cast G _).eq,mul_assoc]
  rw [rearrange,rearrange,one_pow,mul_one] at test
  apply seriesEmbedding_injective m
  rw [map_mul,map_pow]
  exact mul_right_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero j : (j.factorial : LocalDivision K m) ≠ 0) test

/-- In the ramified monomial chart, the target principal coefficient pays both
the Jacobian order and the source vanishing forced by the irregular twist. -/
theorem irregular_target_cost (a : ℕ → PowerSeries K) (j m e : ℕ) (hm : m ≠ 0) (he : e ≠ 0)
    (nonzero : a j ≠ 0) (w : K) (hw : w ≠ 0) (root : w^e = 1) (period : IsPrimitiveRoot (w^m) e)
    (B : PowerSeries K) (pole : constantCoeff B ≠ 0)
    (b : ℕ → LocalDivision K m) (p : PowerSeries K)
    (coefficients : ∀ i, Commute (b i) (localCoordinate K m ^ e))
    (members : ∀ i ≤ j, b i ∈ targetField m e w B)
    (top : b j = seriesEmbedding m (expand e he p))
    (eqn : localOperator m a j = ∑ i ∈ Finset.range (j+1), b i*(targetDerivative m e B)^i) :
    (e-1)*j + (m+1)*(j-j/e) ≤ e*p.order.toNat := by
  have mem : localOperator m a j ∈ targetField m e w B := by
    rw [eqn]
    apply Subfield.sum_mem
    intro i hi
    apply Subfield.mul_mem _ (members i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    exact Subfield.pow_mem _ (Subfield.subset_closure (Set.mem_insert _ _)) _
  have lower := target_field_leading_order a j m e hm he nonzero w hw root period B pole mem
  have pull := principal_pullback m e j he B a b p coefficients top eqn
  have scalar : (e : K) ≠ 0 := by exact_mod_cast he
  have pn : p ≠ 0 := by
    intro h
    rw [h,map_zero] at pull
    exact mul_ne_zero nonzero (pow_ne_zero _ (mul_ne_zero (by simpa only [ne_eq,map_eq_zero_iff C C_injective] using scalar : C (e:K) ≠ 0) (pow_ne_zero _ X_ne_zero))) pull
  have cz : (C (e:K)).order = 0 := by
    by_contra! hn
    exact scalar (by simpa using order_ne_zero_iff_constCoeff_eq_zero.mp hn)
  have orders := congrArg PowerSeries.order pull
  rw [order_mul,order_pow,order_mul,cz,zero_add,order_X_pow,order_expand,
      ← coe_toNat_order nonzero,← coe_toNat_order pn,nsmul_eq_mul,nsmul_eq_mul] at orders
  have equality : (a j).order.toNat+j*(e-1) = e*p.order.toNat := by exact_mod_cast orders
  have estimate : (m+1)*(j-j/e) ≤ (a j).order.toNat := by
    rw [← coe_toNat_order nonzero] at lower
    exact_mod_cast lower
  rw [← equality,Nat.mul_comm (e-1) j,Nat.add_comm]
  exact Nat.add_le_add_right estimate _

/-- The target coefficient field consists of fractions of regular series in
u=z^e. Lower-order coefficients may have poles. -/
def targetScalars (m e : ℕ) (he : e ≠ 0) : Subfield (LocalDivision K m) :=
  Subfield.closure (Set.range ((seriesEmbedding m).comp (expand e he).toRingHom))

theorem irreg_double_triple_cost (a : ℕ → PowerSeries K) (j m e : ℕ) (hm : m ≠ 0) (he : e ≠ 0)
    (nonzero : a j ≠ 0) (w : K) (root : IsPrimitiveRoot w e) (prime : Nat.Prime e) (moving : ¬ e ∣ m)
    (B : PowerSeries K) (pole : constantCoeff B ≠ 0)
    (b : ℕ → LocalDivision K m) (p : PowerSeries K)
    (scalars : ∀ i, b i ∈ targetScalars m e he)
    (top : b j = seriesEmbedding m (expand e he p))
    (eqn : localOperator m a j = ∑ i ∈ Finset.range (j+1), b i*(targetDerivative m e B)^i) :
    (e=2 → j ≤ p.order.toNat) ∧ (e=3 → 10*j ≤ 9*p.order.toNat) := by
  have included : targetScalars (K := K) m e he ≤ targetField m e w B := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨f,rfl⟩
    exact target_series_mem m e he w root.pow_eq_one B f
  have comm (t : LocalDivision K m) (H : t ∈ targetScalars m e he) : Commute t (localCoordinate K m^e) := by
    change t ∈ Subfield.closure _ at H
    induction H using Subfield.closure_induction with
    | mem t ht =>
      obtain ⟨f,rfl⟩ := ht
      change Commute (seriesEmbedding m (expand e he f)) ((seriesEmbedding m X)^e)
      rw [← (seriesEmbedding m).map_pow X e]
      exact (Commute.all _ _).map (seriesEmbedding m)
    | one => exact Commute.one_left _
    | add _ _ _ _ hu hv => exact hu.add_left hv
    | mul _ _ _ _ hu hv => exact hu.mul_left hv
    | neg _ _ h => exact h.neg_left
    | inv _ _ h => exact h.inv_left₀
  have hw : w ≠ 0 := by intro h; have eqn := root.pow_eq_one; rw [h,zero_pow he] at eqn; exact zero_ne_one eqn
  have cost := irregular_target_cost a j m e hm he nonzero w hw root.pow_eq_one
    (root.pow_of_coprime m (prime.coprime_iff_not_dvd.mpr moving).symm) B pole b p (fun i => comm _ (scalars i))
    (fun i _ => included (scalars i)) top eqn
  constructor
  · rintro rfl
    exact CubicDescentBounds.double_point_zeros j (m+1) _ (by omega) (by simpa using cost)
  · rintro rfl
    exact CubicDescentBounds.triple_point_zeros j (m+1) _ (by omega) (by simpa using cost)

end
end CubicScaledOre
