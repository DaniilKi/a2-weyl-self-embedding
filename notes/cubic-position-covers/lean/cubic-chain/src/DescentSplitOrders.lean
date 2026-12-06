import DescentSplitBatch

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance
noncomputable section
variable {K : Type*} [Field K]

/-- A linear difference takes the smaller order at a mark with unequal
input orders. At a tied mark its order may rise. -/
theorem order_linear_difference (a : K) (N D : K[X]) (nn : N≠0) (dn : D≠0) (nd : N-D≠0) :
    min (N.rootMultiplicity a) (D.rootMultiplicity a) ≤ (N-D).rootMultiplicity a ∧
      (N.rootMultiplicity a≠D.rootMultiplicity a →
        (N-D).rootMultiplicity a=min (N.rootMultiplicity a) (D.rootMultiplicity a)) := by
  have lower (P Q : K[X]) (nz : P-Q≠0) :
      min (P.rootMultiplicity a) (Q.rootMultiplicity a) ≤ (P-Q).rootMultiplicity a := by
    apply (le_rootMultiplicity_iff nz).mpr
    exact dvd_sub ((pow_dvd_pow _ (min_le_left _ _)).trans (pow_rootMultiplicity_dvd P a))
      ((pow_dvd_pow _ (min_le_right _ _)).trans (pow_rootMultiplicity_dvd Q a))
  have first := lower N D nd
  have second := lower N (N-D) (by simpa only [sub_sub_cancel] using dn)
  simp only [sub_sub_cancel] at second
  have third := rootMultiplicity_add (p := N-D) (q := D) a (by simpa using nn)
  simp only [sub_add_cancel] at third
  exact ⟨first,fun _ => by omega⟩

/-- For (w−1)³/wⁱ with i=1 or 2, consecutive orders of w give
different orders of the observable, including a unit at either mark. -/
theorem split_observable_orders (a b : K) (N D : K[X]) (nn : N≠0) (dn : D≠0)
    (adj : fractionOrder a N D+1=fractionOrder b N D) (i : ℕ) (shape : i=1 ∨ i=2) :
    (N-D)^3≠0 ∧ fractionOrder a ((N-D)^3) (N^i*D^(3-i)) ≠
      fractionOrder b ((N-D)^3) (N^i*D^(3-i)) := by
  have nd : N-D≠0 := by
    intro z
    rw [sub_eq_zero.mp z] at adj
    simp [fractionOrder] at adj
  have oa := order_linear_difference a N D nn dn nd
  have ob := order_linear_difference b N D nn dn nd
  have pw (t : K) (P : K[X]) (nz : P≠0) (j : ℕ) : (P^j).rootMultiplicity t=j*P.rootMultiplicity t :=
    by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero j nz) nz),ih,Nat.succ_mul]
  refine ⟨pow_ne_zero _ nd,?_⟩
  unfold fractionOrder at adj ⊢
  simp only [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero i nn) (pow_ne_zero (3-i) dn)),
    pw _ _ nn,pw _ _ dn,pw _ _ nd]
  rcases shape with e|e <;> subst i <;> norm_num at * <;> omega

#print axioms order_linear_difference
#print axioms split_observable_orders
end
end CubicDescentAssembly
