import CubicNormalizedGerm
import CubicMeromorphicGerm

namespace CubicComponentBalance.Chart.SourceGerm
open PowerSeries CubicScaledOre CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def twistForm (c : SourceGerm K) (h : positionField) : Meromorphic K :=
  series K (derivative c.T) * meromorphicGerm c.onRegular c.onRegular_injective h

private theorem recover_twist (c : SourceGerm K) (m : ℕ) (h : positionField) :
    c.jacobian m * meromorphicLocal m (c.twistForm h) = c.onPositions m h := by
  have jac : (derivative c.S).subst c.T * derivative c.T = 1 := by
    rw [← derivative_subst c.ht,c.st,derivative_X]
  rw [twistForm,map_mul,meromorphic_series,meromorphicGerm_at,jacobian,← mul_assoc,← map_mul,jac,map_one,one_mul]
  rfl

/-- The actual rational twist at an interior germ has a target translation
whose residual is regular, or has a pole of non-invariant order. The same
translation specializes in every local division ring. -/
theorem twist_dichotomy (c : SourceGerm K) (e : ℕ) (he : e ≠ 0) (h : positionField) :
    ∃ τ ∈ expandedField K e he,
      (∃ R : PowerSeries K, ∀ m : ℕ, c.onPositions m h =
        c.jacobian m * (seriesEmbedding m R + (e : LocalDivision K m) *
          localCoordinate K m^(e-1) * meromorphicLocal m τ)) ∨
      ∃ (m : ℕ) (B : PowerSeries K), m ≠ 0 ∧ ¬ e ∣ m ∧ constantCoeff B ≠ 0 ∧
        c.onPositions m h = c.jacobian m * (-((localCoordinate K m^(m+1))⁻¹ * seriesEmbedding m B) +
          (e : LocalDivision K m)*localCoordinate K m^(e-1)*meromorphicLocal m τ) := by
  obtain ⟨τ,ht,reg | irr⟩ := normalize_polar_form e he (c.twistForm h)
  · obtain ⟨R,H⟩ := reg
    refine ⟨τ,ht,Or.inl ⟨R,?_⟩⟩
    intro m
    rw [← c.recover_twist m h,sub_eq_iff_eq_add.mp H]
    simp only [map_add,map_mul,map_natCast,map_pow,uniformizer,meromorphic_series,localCoordinate]
  · obtain ⟨m,B,hm,moving,pole,H⟩ := irr
    refine ⟨τ,ht,Or.inr ⟨m,B,hm,moving,pole,?_⟩⟩
    have order : -series K B / uniformizer K^(m+1) =
        -((uniformizer K^(m+1))⁻¹ * series K B) := by rw [div_eq_mul_inv,neg_mul,mul_comm]
    rw [← c.recover_twist m h,sub_eq_iff_eq_add.mp H,order]
    simp only [map_add,map_mul,map_natCast,map_pow,map_neg,map_inv₀,uniformizer,meromorphic_series,localCoordinate]

theorem pole_momentum_of_jacobian (c : SourceGerm K) (m e : ℕ) (he : e ≠ 0)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (du : c.onPositions m (sourceDerivation u) = c.jacobian m*((e : LocalDivision K m)*localCoordinate K m^(e-1)))
    (B : PowerSeries K) (τ : LocalDivision K m)
    (twist : c.onPositions m h = c.jacobian m * (-((localCoordinate K m^(m+1))⁻¹ * seriesEmbedding m B) +
          (e : LocalDivision K m)*localCoordinate K m^(e-1)*τ)) :
    c.onOperators m (genericMomentum u h) = targetDerivative m e B + τ := by
  rw [c.local_momentum]
  have nz : c.onPositions m (sourceDerivation u) ≠ 0 :=
    (map_ne_zero_iff _ (c.onPositions m).injective).mpr (fun eq => hn (congrArg Subtype.val eq))
  apply mul_left_cancel₀ nz
  rw [mul_inv_cancel_left₀ nz,du,mul_assoc,mul_add,target_scaled_relation _ _ he,twist]
  change c.jacobian m * localDerivative K m + _ = _
  simp only [mul_add,mul_sub,mul_neg]
  abel

theorem translated_pole_momentum (c : SourceGerm K) (m e : ℕ) (he : e ≠ 0)
    (u h : positionField) (hn : positionDerivative u ≠ 0)
    (monomial : c.onPositions m u = localCoordinate K m^e)
    (B : PowerSeries K) (τ : LocalDivision K m)
    (twist : c.onPositions m h = c.jacobian m * (-((localCoordinate K m^(m+1))⁻¹ * seriesEmbedding m B) +
          (e : LocalDivision K m)*localCoordinate K m^(e-1)*τ)) :
    c.onOperators m (genericMomentum u h) = targetDerivative m e B + τ := by
  exact c.pole_momentum_of_jacobian m e he u h hn (c.derivative_monomial m e u monomial) B τ twist

end
end CubicComponentBalance.Chart.SourceGerm

