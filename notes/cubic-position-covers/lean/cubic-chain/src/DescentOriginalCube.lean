import DescentTriplePencil
import CubicPositionLine
import CubicDistinctFibres

namespace CubicDescentAssembly
open Polynomial IntermediateField CubicRamification
open CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm

theorem infinity_index_base_change {k K : Type*} [Field k] [Field K] [CharZero k] [CharZero K]
    (ι : k →+* K) (N D : Polynomial k) :
    infinityIndex (N.map ι) (D.map ι) = infinityIndex N D := by
  have shift := natDegree_map_eq_of_injective ι.injective
    (N-C (N.leadingCoeff/D.leadingCoeff)*D)
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,map_div₀] at shift
  simp only [infinityIndex,natDegree_map_eq_of_injective ι.injective,
    leadingCoeff_map_of_injective ι.injective,shift]

/-- For an actual embedded cubic, the other geometric triple point gives a
nonzero centre over ℚ(r), and the normalized cube belongs to the original
target position field. The original source-line variable is t=1/x. -/
theorem original_infinity_triple_cube {K : Type*} [Field K] [CharZero K]
    (ι : BaseLine →+* K) (u : positionField)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (inf : infinityIndex ((positionLineEquiv u).num.map ι) ((positionLineEquiv u).denom.map ι)=3)
    (z : K) (zn : z ≠ 0)
    (triple : fibreIndex ((positionLineEquiv u).num.map ι) ((positionLineEquiv u).denom.map ι) z=3) :
    ∃ s : BaseLine, s ≠ 0 ∧ ι s=z ∧
      embedLine ((1-RatFunc.X/RatFunc.C s : SourceLine)^3) ∈ targetPositions u := by
  let v := positionLineEquiv u
  let N := v.num.map ι
  let D := v.denom.map ι
  have inf0 : infinityIndex v.num v.denom=3 := (infinity_index_base_change ι _ _).symm.trans inf
  change fibreIndex N D z=3 at triple
  obtain ⟨s,sz,fields⟩ : ∃ s : BaseLine, ι s=z ∧
      positionSpan v=positionSpan ((RatFunc.X-RatFunc.C s)^3) := by
    by_cases pole : D.eval z=0
    · apply actual_pencil_triple_target ι v degree inf0 0 1 z
      simpa only [map_zero,zero_mul,map_one,one_mul,zero_add,fibreIndex,if_pos pole] using triple
    · apply actual_pencil_triple_target ι v degree inf0 1 (-(N.eval z/D.eval z)) z
      simpa only [N,D,map_one,one_mul,map_neg,neg_mul,← sub_eq_add_neg,fibreIndex,if_neg pole] using triple
  have sn : s ≠ 0 := by intro h; exact zn (sz.symm.trans (h ▸ map_zero ι))
  let S := positionSpan v
  have term : (RatFunc.X-RatFunc.C s)^3 ∈ S := by
    change _ ∈ positionSpan v
    rw [fields]
    exact IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have nz : (RatFunc.C s : SourceLine) ≠ 0 := (map_ne_zero_iff _ RatFunc.C_injective).mpr sn
  have ident : (1-RatFunc.X/RatFunc.C s : SourceLine)=(RatFunc.X-RatFunc.C s)/(-RatFunc.C s) := by
    field_simp
    <;> ring
  refine ⟨s,sn,sz,?_⟩
  rw [← target_line_image]
  refine ⟨_,?_,rfl⟩
  rw [ident,div_pow]
  exact S.div_mem term (S.pow_mem (S.neg_mem (S.algebraMap_mem s)) 3)

#print axioms infinity_index_base_change
#print axioms original_infinity_triple_cube
end
end CubicDescentAssembly
