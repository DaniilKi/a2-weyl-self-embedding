import AlgebraicAnalysis.Ore.Associativity

namespace CubicOreProduct
open AlgebraicAnalysis AlgebraicAnalysis.OreDivision Polynomial

theorem coefficient_top {B : Type*} [Ring B] (δ : OreDivisionDerivation B) (p q : Polynomial B)
    (hp : p ≠ 0) (hq : q ≠ 0) :
    (rightMul δ p q).coeff (p.natDegree+q.natDegree) = p.leadingCoeff*q.leadingCoeff := by
  rw [rightMul,Polynomial.coeff_sum,Polynomial.sum_def]
  rw [Finset.sum_eq_single q.natDegree]
  · exact rightMulMonomial_coeff_top δ p hp (q.coeff q.natDegree) q.natDegree
  · intro j hj hne
    have hj' := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp j hj) hne
    have strict : (p.natDegree+j : WithBot ℕ) < (p.natDegree+q.natDegree : WithBot ℕ) := by
      exact_mod_cast Nat.add_lt_add_left hj' p.natDegree
    exact Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_le_of_lt (rightMulMonomial_degree_le δ p (q.coeff j) j) strict)
  · simp [Polynomial.natDegree_mem_support_of_nonzero hq]

end CubicOreProduct
