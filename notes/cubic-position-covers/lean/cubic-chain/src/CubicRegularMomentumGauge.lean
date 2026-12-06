import CubicTwistDichotomy
import CubicRegularGauge

namespace CubicComponentBalance.Chart.SourceGerm
open CubicScaledOre CubicRamification PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem scalar_comm (m : ℕ) (g : PowerSeries K) (τ : Meromorphic K) :
    Commute (seriesEmbedding m g) (meromorphicLocal m τ) := by
  rw [← meromorphic_series]
  exact (Commute.all _ _).map _

private theorem conjugate_scaled {D : Type*} [DivisionRing D] (J C V V₀ G R T d : D)
    (nz : J*C ≠ 0) (cg : Commute C G) (tg : Commute T G)
    (v : (J*C)*V=J*d+J*(R+C*T)) (base : C*V₀=d)
    (gauge : G*(d+R)=d*G) : G*V=(V₀+T)*G := by
  have h : C*V=d+(R+C*T) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul nz : J ≠ 0)
    rw [← mul_assoc,mul_add,v]
  apply mul_left_cancel₀ (right_ne_zero_of_mul nz : C ≠ 0)
  rw [← mul_assoc,cg.eq,mul_assoc,h,← add_assoc,mul_add,gauge,
      ← mul_assoc C,mul_add,base,add_mul]
  congr 1
  rw [← mul_assoc,← cg.eq,mul_assoc,mul_assoc,tg.eq]

/-- With regular residual form, a unit series conjugates the original
target momentum to the untwisted one plus a meromorphic target scalar. -/
theorem regular_gauge_of_jacobian (c : SourceGerm K) (m e : ℕ) (he : e ≠ 0)
    (u h : positionField) (hn : positionDerivative u ≠ 0) (du : c.onPositions m (sourceDerivation u) = c.jacobian m*((e : LocalDivision K m)*localCoordinate K m^(e-1)))
    (R : PowerSeries K) (τ : Meromorphic K)
    (twist : c.onPositions m h = c.jacobian m * (seriesEmbedding m R +
      (e : LocalDivision K m)*localCoordinate K m^(e-1)*meromorphicLocal m τ)) :
    ∃ g : PowerSeries K, constantCoeff g = 1 ∧
      seriesEmbedding m g * c.onOperators m (genericMomentum u h) =
        (targetDerivative m e (0 : PowerSeries K)+meromorphicLocal m τ)*seriesEmbedding m g := by
  obtain ⟨g,unit,gauge⟩ := regular_gauge m R
  refine ⟨g,unit,?_⟩
  let C₀ := (e : LocalDivision K m)*localCoordinate K m^(e-1)
  have nz : c.onPositions m (sourceDerivation u) ≠ 0 :=
    (map_ne_zero_iff _ (c.onPositions m).injective).mpr (fun eq => hn (congrArg Subtype.val eq))
  have zcomm := (Commute.all (X : PowerSeries K) g).map (seriesEmbedding m)
  have cg : Commute C₀ (seriesEmbedding m g) :=
    (Nat.commute_cast _ e).symm.mul_left (zcomm.pow_left _)
  apply conjugate_scaled (c.jacobian m) C₀ _ _ _ (seriesEmbedding m R) _ (localDerivative K m)
    (du ▸ nz) cg (scalar_comm m g τ).symm
  · rw [← du,c.local_momentum,mul_inv_cancel_left₀ nz,twist]; rfl
  · simpa only [map_zero,mul_zero,sub_zero] using target_scaled_relation (K := K) m e he 0
  · have gn : g ≠ 0 := by intro h; simp [h] at unit
    have nzg := (map_ne_zero_iff _ (seriesEmbedding_injective m)).mpr gn
    have H := congrArg (fun v => v * seriesEmbedding m g) gauge
    simpa only [mul_assoc,inv_mul_cancel₀ nzg,mul_one] using H

theorem regular_momentum_gauge (c : SourceGerm K) (m e : ℕ) (he : e ≠ 0)
    (u h : positionField) (hn : positionDerivative u ≠ 0) (mon : c.onPositions m u = localCoordinate K m^e)
    (R : PowerSeries K) (τ : Meromorphic K)
    (twist : c.onPositions m h = c.jacobian m * (seriesEmbedding m R +
      (e : LocalDivision K m)*localCoordinate K m^(e-1)*meromorphicLocal m τ)) :
    ∃ g : PowerSeries K, constantCoeff g = 1 ∧
      seriesEmbedding m g * c.onOperators m (genericMomentum u h) =
        (targetDerivative m e (0 : PowerSeries K)+meromorphicLocal m τ)*seriesEmbedding m g := by
  exact c.regular_gauge_of_jacobian m e he u h hn (c.derivative_monomial m e u mon) R τ twist

end
end CubicComponentBalance.Chart.SourceGerm
