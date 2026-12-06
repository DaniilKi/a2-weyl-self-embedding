import CubicFiniteIrregularCost
import CubicGermFaithfulness

namespace CubicScaledOre
open PowerSeries CubicOreDescent
noncomputable section
variable {K F : Type*} [Field K] [CharZero K] [DivisionRing F]

theorem polynomial_shifted_cost (m e : ℕ) (hm : m ≠ 0) (he : e ≠ 0)
    (B : PowerSeries K) (pole : constantCoeff B ≠ 0)
    (w : K) (root : IsPrimitiveRoot w e) (prime : Nat.Prime e) (moving : ¬e ∣ m)
    (W : LocalDivision K m) (member : W ∈ targetField m e w B)
    (unitW : CubicPrincipalCoefficient.bracket (localCoordinate K m^e) W = 1)
    (L : LocalDivision K m) (nz : L ≠ 0) (f : F →+* LocalDivision K m)
    (scalars : ∀ v, f v ∈ targetScalars m e he)
    (reg : ∃ (a : ℕ → PowerSeries K) (n : ℕ), L=localOperator m a n) (p : Polynomial F)
    (repr : L=∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i)*W^i) :
    p ≠ 0 ∧ ∃ v : PowerSeries K, f p.leadingCoeff = seriesEmbedding m (expand e he v) ∧
      (e=2 → p.natDegree ≤ v.order.toNat) ∧ (e=3 → 10*p.natDegree ≤ 9*v.order.toNat) := by
  have pn : p ≠ 0 := by
    intro h
    rw [h] at repr
    simp only [Polynomial.coeff_zero,map_zero,zero_mul,Finset.sum_const_zero] at repr
    exact nz repr
  have bn : f (p.coeff p.natDegree) ≠ 0 := (map_ne_zero_iff _ f.injective).mpr (Polynomial.leadingCoeff_ne_zero.mpr pn)
  obtain ⟨a,n,src⟩ := reg
  have sn : localOperator m a n ≠ 0 := by rw [← src]; exact nz
  unfold localOperator at sn
  obtain ⟨j,an,trim⟩ := @trim_order (PowerSeries K) (LocalDivision K m) _ _ (seriesEmbedding (K := K) m) (localDerivative K m) a n sn
  have eqn : localOperator m a j = ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i)*W^i :=
    trim.symm.trans (src.symm.trans repr)
  obtain ⟨jk,v,lead,dbl,trp⟩ := finite_shifted_cost m e j p.natDegree hm he w root prime moving B pole W member unitW a
    (fun i => f (p.coeff i)) an bn (fun i => scalars _) eqn
  rw [jk] at dbl trp
  exact ⟨pn,v,lead,dbl,trp⟩

theorem polynomial_cost (m e : ℕ) (hm : m ≠ 0) (he : e ≠ 0)
    (B : PowerSeries K) (pole : constantCoeff B ≠ 0)
    (w : K) (root : IsPrimitiveRoot w e) (prime : Nat.Prime e) (moving : ¬e ∣ m)
    (L : LocalDivision K m) (nz : L ≠ 0) (f : F →+* LocalDivision K m)
    (scalars : ∀ v, f v ∈ targetScalars m e he)
    (reg : ∃ (a : ℕ → PowerSeries K) (n : ℕ), L=localOperator m a n) (p : Polynomial F)
    (repr : L=∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i)*(targetDerivative m e B)^i) :
    p ≠ 0 ∧ ∃ v : PowerSeries K, f p.leadingCoeff = seriesEmbedding m (expand e he v) ∧
      (e=2 → p.natDegree ≤ v.order.toNat) ∧ (e=3 → 10*p.natDegree ≤ 9*v.order.toNat) := by
  apply polynomial_shifted_cost m e hm he B pole w root prime moving (targetDerivative m e B)
      (Subfield.subset_closure (Set.mem_insert _ _)) (target_unit_bracket m e he B) L nz f scalars reg p repr

end
end CubicScaledOre
