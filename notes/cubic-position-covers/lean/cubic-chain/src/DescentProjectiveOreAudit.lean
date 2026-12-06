import DescentProjectiveOre
namespace CubicDescentAssembly.ProjectiveShift
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem matched_bracket_monomial_witness (A AR B BR : NormalOperator K) (twist : K)
    (ha : MatchedCharts A AR twist) (hb : MatchedCharts B BR twist) :
    ∃ n : ℕ, compositeCoefficient (toOre A) (toOre B) (n : ℤ) 0 -
      compositeCoefficient (toOre B) (toOre A) (n : ℤ) 0 ≠ 1 := by
  by_contra! same
  apply matched_ore_bracket_diagonal_ne_one A AR B BR twist ha hb
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
  rintro _ ⟨n,rfl⟩
  simpa only [Set.mem_setOf_eq,eval_sub,eval_one,← eval_oreProductRow,Int.cast_natCast] using same n

omit [CharZero K] in
private theorem single_pair (i j : ℤ) (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    oreProductRow (Finsupp.single i p) (Finsupp.single j q) 0 =
      if i+j=0 then p.comp (X+C (j : K))*q else 0 := by
  simp [oreProductRow,Finsupp.support_single _ hp,Finsupp.support_single _ hq]

/-- [∂,z] and [z,∂] have opposite unit diagonal in the single affine chart. -/
theorem ordinary_sign_control :
    let d : OreRows K := Finsupp.single (-1) X;
    let z : OreRows K := Finsupp.single 1 1;
    (oreProductRow d z 0 - oreProductRow z d 0 = 1) ∧
      (oreProductRow z d 0 - oreProductRow d z 0 = -1) := by
  dsimp only
  rw [single_pair _ _ _ _ X_ne_zero one_ne_zero,single_pair _ _ _ _ one_ne_zero X_ne_zero]
  simp

omit [CharZero K] in
theorem zero_shift_control (A B : OreRows K) : localBracket A B 0 = 0 := by
  simp [localBracket,mul_comm]

end
end CubicDescentAssembly.ProjectiveShift
#print axioms CubicDescentAssembly.ProjectiveShift.matched_bracket_monomial_witness
#print axioms CubicDescentAssembly.ProjectiveShift.ordinary_sign_control
#print axioms CubicDescentAssembly.ProjectiveShift.zero_shift_control

