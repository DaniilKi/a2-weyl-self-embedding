import DescentProjectiveNormalAudit

namespace CubicDescentAssembly.ProjectiveShift
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

abbrev OreRows (K : Type*) [Field K] := ℤ →₀ K[X]

/-- Normal-ordered product (z^i f(E))(z^j g(E)) = z^(i+j) f(E+j)g(E). -/
def oreProductRow (A B : OreRows K) (r : ℤ) : K[X] :=
  ∑ i ∈ A.support, ∑ j ∈ B.support,
    if i+j = r then (A i).comp (X+C (j : K))*B j else 0

/-- Coefficient at z^(n+r) after applying B to z^n and then A to every
resulting monomial. All Laurent exponents and finite supports are allowed. -/
def compositeCoefficient (A B : OreRows K) (n r : ℤ) : K :=
  ∑ j ∈ B.support, ∑ i ∈ A.support,
    if i+j = r then (B j).eval (n : K)*(A i).eval ((n+j : ℤ) : K) else 0

theorem eval_oreProductRow (A B : OreRows K) (n r : ℤ) :
    (oreProductRow A B r).eval (n : K) = compositeCoefficient A B n r := by
  unfold oreProductRow compositeCoefficient
  rw [Finset.sum_comm]
  simp only [eval_finsetSum]
  congr! 2 with j hj i hi
  split <;> simp [eval_comp,mul_comm]

/-- Any finite ordinary differential normal form has its exact finite Ore support. -/
def toOre (A : NormalOperator K) : OreRows K :=
  (A.terms.map fun t => Finsupp.single ((t.1 : ℤ)-(t.2.1 : ℤ))
    (C t.2.2 * descPochhammer K t.2.1)).sum

theorem toOre_apply (A : NormalOperator K) (i : ℤ) : toOre A i = normalRows A i := by
  obtain ⟨ts⟩ := A
  induction ts with
  | nil => simp [toOre,normalRows]
  | cons t ts ih =>
    simpa [toOre,normalRows,Finsupp.single_apply] using
      congrArg (fun q : K[X] => (if (t.1 : ℤ)-(t.2.1 : ℤ)=i then C t.2.2*descPochhammer K t.2.1 else 0)+q) ih

private theorem take_opposite (B : OreRows K) (i : ℤ) (v : ℤ → K[X])
    (vanish : B (-i) = 0 → v (-i) = 0) :
    (∑ j ∈ B.support, if i+j=0 then v j else 0) = v (-i) := by
  rw [Finset.sum_eq_single (-i)]
  · simp
  · intro j _ h
    rw [if_neg (by omega)]
  · intro h
    simp [vanish (Finsupp.notMem_support_iff.mp h)]

def localBracket (A B : OreRows K) (i : ℤ) : K[X] :=
    (A i).comp (X+C ((-i : ℤ) : K))*B (-i) -
    (B (-i)).comp (X+C (i : K))*A i

theorem diagonal_bracket (A B : OreRows K) :
    oreProductRow A B 0 - oreProductRow B A 0 =
      ∑ i ∈ A.support, localBracket A B i := by
  unfold oreProductRow
  rw [Finset.sum_comm (s := B.support), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [add_comm _ i]
  rw [take_opposite B i _ (by intro h; simp [h]),
      take_opposite B i _ (by intro h; simp [h])]
  rfl

private def indicial (f g : K[X]) (m : ℕ) := f.comp (X+C (-(m : K)))*g
private theorem shifted_indicial (f g : K[X]) (m : ℕ) :
    (indicial f g m).comp (X+C (m : K)) = g.comp (X+C (m : K))*f := by
  unfold indicial
  rw [mul_comp,comp_assoc,add_comp,X_comp,C_comp]
  rw [show (X+C (m : K))+C (-(m : K)) = X by simp]
  simp [mul_comm]

/-- The zero-shift coefficient of the actual Ore commutator of two matched
ordinary operators differs from one. Each exponent in A's true support is
counted once; positive and negative exponents specify the two orientations. -/
theorem matched_ore_bracket_diagonal_ne_one [CharZero K] (A AR B BR : NormalOperator K) (twist : K)
    (ha : MatchedCharts A AR twist) (hb : MatchedCharts B BR twist) :
    oreProductRow (toOre A) (toOre B) 0 - oreProductRow (toOre B) (toOre A) 0 ≠ 1 := by
  rw [diagonal_bracket]
  let f (i : ℤ) := if i < 0 then -(normalRows B (i.natAbs : ℤ)) else normalRows A (i.natAbs : ℤ)
  let g (i : ℤ) := if i < 0 then normalRows A (-(i.natAbs : ℤ)) else normalRows B (-(i.natAbs : ℤ))
  have neg (i : ℤ) (j : ℕ) (hj : j < i.natAbs) : (g i).eval (j : K)=0 := by
    unfold g
    split
    · exact (normal_chart_roots ha _ _ hj).1
    · exact (normal_chart_roots hb _ _ hj).1
  have pos (i : ℤ) (j : ℕ) (hj : j < i.natAbs) : (f i).eval (twist-(j : K))=0 := by
    unfold f
    split
    · simp only [eval_neg,(normal_chart_roots hb _ _ hj).2,neg_zero]
    · exact (normal_chart_roots ha _ _ hj).2
  have obs := opposite_shift_sum_ne_one (toOre A).support Int.natAbs f g twist
    (fun i _ => neg i) (fun i _ => pos i)
  apply fun eqn => obs (Eq.trans ?_ eqn)
  apply Finset.sum_congr rfl
  intro i _
  change indicial (f i) (g i) i.natAbs - (indicial (f i) (g i) i.natAbs).comp _ = _
  rw [shifted_indicial]
  by_cases hi : i < 0
  · have hnat : (i.natAbs : ℤ) = -i := by omega
    have hcast : (i.natAbs : K) = -(i : K) := by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z : K)) hnat
    simp [indicial,localBracket,f,g,hi,hcast,toOre_apply,abs_of_neg hi]
    ring
  · have hnat : (i.natAbs : ℤ) = i := by omega
    have hcast : (i.natAbs : K) = (i : K) := by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z : K)) hnat
    simp [indicial,localBracket,f,g,hi,hcast,toOre_apply,abs_of_nonneg (le_of_not_gt hi)]

end
end CubicDescentAssembly.ProjectiveShift
#print axioms CubicDescentAssembly.ProjectiveShift.eval_oreProductRow
#print axioms CubicDescentAssembly.ProjectiveShift.matched_ore_bracket_diagonal_ne_one

