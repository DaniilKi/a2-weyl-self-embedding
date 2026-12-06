import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.Roots

namespace CubicDescentBounds

/-- On a descended chart, preservation of the constants obstructs a unit
bracket as soon as the constant section is nonzero. This also applies
to any common invariant line of the two induced operators. -/
theorem no_unit_on_invariant_line {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (P Q : Module.End K V) (v : V) (hv : v ≠ 0) (p q : K)
    (hp : P v = p • v) (hq : Q v = q • v) : Q*P-P*Q ≠ 1 := by
  intro h
  have he := congrArg (fun F : Module.End K V => F v) h
  change Q (P v) - P (Q v) = v at he
  rw [hp,hq,map_smul,map_smul,hp,hq,smul_smul,smul_smul,mul_comm p q,sub_self] at he
  exact hv he.symm

/-- The arithmetic step in the one-omitted-triple-point case, including
the rational point at infinity (represented by none). -/
theorem rational_projective_cube_injective :
    Function.Injective (Option.map (fun x : ℚ => x^3)) := by
  intro x y h
  cases x <;> cases y <;> simp_all
  rename_i a b
  by_contra hab
  have hd : (a-b)^2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  have hp : 0 < a^2+a*b+b^2 := by nlinarith [sq_nonneg (a+b)]
  have hz : (a-b)*(a^2+a*b+b^2)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with e | e
  · exact hab (sub_eq_zero.mp e)
  · linarith

/-- The number of ordered Weyl monomials outgrows the dimension bound
in the four-simple-branch case. The left side counts twice the monomials. -/
theorem four_branch_growth (h : ℕ) :
    2 * (1 + h*(2*h+2)/2) < (2*h+3)*(2*h+4) := by
  have e : h*(2*h+2) = (h*(h+1))*2 := by ring
  rw [e, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  nlinarith

/-- Ramification index two: regularity and the two translated roots
force at least j target zeros at a double point. -/
theorem double_point_zeros (j l m : ℕ) (hl : 2 ≤ l)
    (h : j+l*(j-j/2) ≤ 2*m) : j ≤ m := by
  have := Nat.mul_le_mul_right (j-j/2) hl
  omega

/-- Ramification index three: three translated roots force the contribution
of a triple point to exceed j as soon as j is positive. -/
theorem triple_point_zeros (j l m : ℕ) (hl : 2 ≤ l)
    (h : 2*j+l*(j-j/3) ≤ 3*m) : 10*j ≤ 9*m := by
  have := Nat.mul_le_mul_right (j-j/3) hl
  omega

/-- Distinct translates of a root consume their full multiplicity in the
initial polynomial of a chart-regular operator. -/
private theorem orbit_le_roots {K : Type*} [Field K] (p : Polynomial K)
    (S : Finset K) (k : ℕ) (h : ∀ t ∈ S, k ≤ p.rootMultiplicity t) :
    k • S.val ≤ p.roots := by
  classical
  apply Multiset.le_iff_count.mpr
  intro t
  rw [Multiset.count_nsmul, Polynomial.count_roots]
  by_cases ht : t ∈ S
  · rw [Multiset.count_eq_one_of_mem S.nodup ht, mul_one]
    exact h t ht
  · simp [ht]

theorem translated_roots_bound {K : Type*} [Field K] (p : Polynomial K)
    (S : Finset K) (k : ℕ) (h : ∀ t ∈ S, k ≤ p.rootMultiplicity t) :
    k*S.card ≤ p.natDegree := by
  have he := (Multiset.card_le_card (orbit_le_roots p S k h)).trans p.card_roots'
  simpa using he

/-- At four distinct finite branch values a degree-2j symbol carrying
the required zeros is proportional to one prescribed polynomial (even j)
or vanishes (odd j). The coordinate at infinity is chosen off the four
branch values. -/
theorem four_branch_symbol {K : Type*} [Field K] (p : Polynomial K) (j : ℕ)
    (S : Finset K) (hS : S.card = 4) (hp : p ≠ 0) (hd : p.natDegree ≤ 2*j)
    (hm : ∀ t ∈ S, (j+1)/2 ≤ p.rootMultiplicity t) :
    j%2 = 0 ∧ ∃ c : K, p =
      ((((j+1)/2) • S.val).map (fun t => Polynomial.X-Polynomial.C t)).prod * Polynomial.C c := by
  let roots := ((j+1)/2) • S.val
  let g : Polynomial K := (roots.map (fun t => Polynomial.X-Polynomial.C t)).prod
  have hdiv : g ∣ p := (Multiset.prod_X_sub_C_dvd_iff_le_roots hp roots).2 (orbit_le_roots _ _ _ hm)
  obtain ⟨q,hq⟩ := hdiv
  have hdeg : g.natDegree = ((j+1)/2)*4 := by
    rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
    simp [roots,hS]
  have hne : g*q ≠ 0 := hq ▸ hp
  have he : p.natDegree = g.natDegree+q.natDegree := by
    rw [hq, Polynomial.natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]
  refine ⟨by omega, q.coeff 0,?_⟩
  change p = g*Polynomial.C (q.coeff 0)
  rw [← Polynomial.eq_C_of_natDegree_eq_zero (show q.natDegree=0 by omega)]
  exact hq

/-- In the marked non-Galois cubic case, one interior double and one
interior triple point force the whole positive-order symbol to vanish
once the local pullback bounds have been established. -/
theorem two_irregular_points {K : Type*} [Field K] (p : Polynomial K)
    (s t : K) (hst : s ≠ t) (j : ℕ) (hj : 0 < j)
    (hd : p.natDegree ≤ 2*j)
    (hs : j ≤ p.rootMultiplicity s) (ht : 10*j ≤ 9*p.rootMultiplicity t) : False := by
  classical
  let roots := Multiset.replicate (p.rootMultiplicity s) s +
    Multiset.replicate (p.rootMultiplicity t) t
  have hle : roots ≤ p.roots := by
    apply Multiset.le_iff_count.mpr
    intro a
    rw [Polynomial.count_roots]
    by_cases has : a=s
    · subst a; simp [roots,Multiset.count_replicate,hst,Ne.symm hst]
    by_cases hat : a=t
    · subst a; simp [roots,Multiset.count_replicate,hst,Ne.symm hst]
    · simp [roots,Multiset.count_replicate,Ne.symm has,Ne.symm hat]
  have hh := (Multiset.card_le_card hle).trans p.card_roots'
  simp [roots] at hh
  omega

end CubicDescentBounds
