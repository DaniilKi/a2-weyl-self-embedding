import CubicLocalDivision

namespace CubicScaledOre
open AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreRightQuotient PowerSeries
noncomputable section
variable {K : Type*} [Field K]

def seriesEmbedding (m : ℕ) : PowerSeries K →+* LocalDivision K m :=
  (includeRegular m).comp (cf m)

def localCoordinate (K : Type*) [Field K] (m : ℕ) : LocalDivision K m :=
  seriesEmbedding m X

theorem seriesEmbedding_injective (m : ℕ) : Function.Injective (seriesEmbedding (K := K) m) :=
  (includeRegular_injective m).comp (normalCoefficient_injective (scaled K m))

theorem localCoordinate_ne_zero (m : ℕ) : localCoordinate K m ≠ 0 :=
  fun h => X_ne_zero (seriesEmbedding_injective m (h.trans (seriesEmbedding m).map_zero.symm))

def localDerivative (K : Type*) [Field K] (m : ℕ) : LocalDivision K m :=
  (localCoordinate K m ^ (m+1))⁻¹ * includeRegular m (Z K m)

theorem momentum_eq (m : ℕ) : includeRegular m (Z K m) =
    localCoordinate K m ^ (m+1) * localDerivative K m := by
  simp only [localDerivative,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (localCoordinate_ne_zero m)),one_mul]

private theorem shift_power (m n : ℕ) :
    (Z K m-cf m (C (n : K)*X^m))*cf m (X^n) = cf m (X^n)*Z K m := by
  have contraction : (scaled K m) (X^n) = (C (n : K)*X^m)*X^n := by
    cases n with
    | zero => simp [scaled]
    | succ n =>
      change X^(m+1)*derivative (X^(n+1)) = _
      rw [derivative_pow,derivative_X,mul_one]
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,map_add,map_one,map_natCast,pow_succ]
      ring
  rw [sub_mul,normalVariable_mul_coefficient,← map_mul,contraction,add_sub_cancel_right]

theorem scaledDerivative_realized (m i : ℕ) :
    includeRegular m (scaledDerivative K m i) =
      localCoordinate K m ^ ((m+1)*i) * localDerivative K m ^ i := by
  induction i with
  | zero => simp [scaledDerivative]
  | succ i ih =>
    let z := localCoordinate K m
    let d := localDerivative K m
    have lift := congrArg (includeRegular (K := K) m) (shift_power (K := K) m ((m+1)*i))
    have power : includeRegular m (cf m (X^((m+1)*i))) = z^((m+1)*i) := (seriesEmbedding m).map_pow _ _
    simp only [(includeRegular m).map_mul,power] at lift
    rw [scaledDerivative,map_mul,ih,← mul_assoc,Nat.mul_comm i (m+1),lift,momentum_eq]
    change z^((m+1)*i)*(z^(m+1)*d)*d^i = z^((m+1)*(i+1))*d^(i+1)
    rw [Nat.mul_add,Nat.mul_one,pow_add z ((m+1)*i) (m+1),pow_succ' d]
    simp only [mul_assoc]

/-- A finite normal operator with arbitrary regular coefficients, realized as a
rational differential operator in the faithful local division ring. -/
def localOperator (m : ℕ) (a : ℕ → PowerSeries K) (j : ℕ) : LocalDivision K m :=
  ∑ i ∈ Finset.range (j+1), seriesEmbedding m (a i)*localDerivative K m ^ i

theorem clear_realized (m : ℕ) (a : ℕ → PowerSeries K) (j : ℕ) :
    includeRegular m (clear a j m) = localCoordinate K m ^ ((m+1)*j)*localOperator m a j := by
  rw [clear,map_sum,localOperator,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have le : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [map_mul,scaledDerivative_realized,← mul_assoc,← mul_assoc]
  apply congrArg (· * localDerivative K m ^ i)
  change seriesEmbedding m (shifted a j m i) * (seriesEmbedding m X)^_ =
    (seriesEmbedding m X)^_ * seriesEmbedding m (a i)
  rw [← map_pow,← map_pow,← map_mul,← map_mul]
  apply congrArg (seriesEmbedding m)
  rw [shifted,mul_right_comm,← pow_add,← Nat.mul_add,Nat.sub_add_cancel le]

end
end CubicScaledOre
