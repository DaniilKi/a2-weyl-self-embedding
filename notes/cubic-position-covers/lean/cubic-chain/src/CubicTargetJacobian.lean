import CubicPrincipalPullback

namespace CubicScaledOre
open PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem constants_injective (m : ℕ) : Function.Injective ((seriesEmbedding m).comp (C (R := K))) :=
  (seriesEmbedding_injective m).comp C_injective

private instance localCharZero (m : ℕ) : CharZero (LocalDivision K m) :=
  charZero_of_injective_ringHom (constants_injective m)

/-- The local momentum for a monomial parameter, before dividing by its Jacobian. -/
theorem target_scaled_relation (m e : ℕ) (he : e ≠ 0) (B : PowerSeries K) :
    ((e : LocalDivision K m)*localCoordinate K m^(e-1))*targetDerivative m e B =
      localDerivative K m - (localCoordinate K m^(m+1))⁻¹*seriesEmbedding m B := by
  let z := localCoordinate K m
  have nz : z ≠ 0 := localCoordinate_ne_zero m
  have ne : (e : LocalDivision K m) ≠ 0 := by exact_mod_cast he
  apply mul_left_cancel₀ (pow_ne_zero (m+1) nz)
  change z^(m+1)*(((e : LocalDivision K m)*z^(e-1))*targetDerivative m e B) = _
  have regroup : z^(m+1)*((e : LocalDivision K m)*z^(e-1))=z^(m+e)*(e : LocalDivision K m) := by
    rw [← (Nat.commute_cast (z^(e-1)) e).eq,← mul_assoc,← pow_add,show m+1+(e-1)=m+e by omega]
  rw [← mul_assoc,regroup,targetDerivative,mul_assoc, mul_inv_cancel_left₀ ne]
  change z^(m+e)*((z^(m+e))⁻¹*_) = _
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ nz),momentum_eq,mul_sub,mul_inv_cancel_left₀ (pow_ne_zero _ nz)]

end
end CubicScaledOre
