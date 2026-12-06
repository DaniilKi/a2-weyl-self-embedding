import CubicFixedRowCost

namespace CubicScaledOre
open PowerSeries CubicOreDescent CubicPrincipalCoefficient
noncomputable section
variable {K F : Type*} [Field K] [CharZero K] [DivisionRing F]

/-- If a global target row represents a regular source operator and its
target coordinate has a regular series germ, the leading coefficient is
regular there. This also covers simple points and arbitrary twists. -/
theorem regular_row_leading (m : ℕ) (U : PowerSeries K) (dn : derivative U ≠ 0)
    (W : LocalDivision K m) (unit : bracket (seriesEmbedding m U) W = 1)
    (L : LocalDivision K m) (nz : L ≠ 0) (f : F →+* LocalDivision K m)
    (comm : ∀ a, Commute (f a) (seriesEmbedding m U))
    (reg : ∃ (a : ℕ → PowerSeries K) (n : ℕ), L=localOperator m a n) (p : Polynomial F)
    (repr : L=∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i)*W^i) :
    ∃ v : PowerSeries K, f p.leadingCoeff = seriesEmbedding m v := by
  let emb := seriesEmbedding (K := K) m
  let : CharZero (LocalDivision K m) := charZero_of_injective_ringHom (f := emb.comp (C (R := K)))
    ((seriesEmbedding_injective m).comp C_injective)
  have pn : p ≠ 0 := by
    intro hz; rw [hz] at repr
    simp only [Polynomial.coeff_zero,map_zero,zero_mul,Finset.sum_const_zero] at repr
    exact nz repr
  obtain ⟨a,n,src⟩ := reg
  have sn : localOperator m a n ≠ 0 := src ▸ nz
  unfold localOperator at sn
  obtain ⟨j,an,trim⟩ := @trim_order (PowerSeries K) (LocalDivision K m) _ _ emb (localDerivative K m) a n sn
  have eqn := trim.symm.trans (src.symm.trans repr)
  have acts := localDerivative_on_series m U
  have fixed (b : PowerSeries K) : Commute (emb b) (emb U) := (Commute.all _ _).map emb
  obtain ⟨_,top⟩ := compare_orders (emb U) (localDerivative K m) W (emb (derivative U)) acts unit
    (fixed _) ((map_ne_zero_iff _ (seriesEmbedding_injective m)).mpr dn)
    (fun i => emb (a i)) (fun i => f (p.coeff i)) (fun i => fixed _) (fun i => comm _) j p.natDegree
    ((map_ne_zero_iff _ (seriesEmbedding_injective m)).mpr an)
    ((map_ne_zero_iff _ f.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr pn)) eqn
  exact ⟨a j*(derivative U)^j,by rw [map_mul,map_pow]; exact top.symm⟩

end
end CubicScaledOre
