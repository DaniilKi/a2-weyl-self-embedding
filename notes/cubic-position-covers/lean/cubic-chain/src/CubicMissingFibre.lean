import CubicTensorBudget
import CubicMarkedFibres

namespace CubicComponentBalance
open Polynomial Classical
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- A polynomial whose geometric zeros all lie at zero is one monomial;
the exponent is its actual affine degree. -/
theorem monomial_of_missing_preimages (P : Polynomial K) (pn : P ≠ 0)
    (absent : ∀ a : K, a ≠ 0 → P.eval a ≠ 0) :
    P = C P.leadingCoeff * X^P.natDegree := by
  obtain ⟨G,fac,nd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn 0
  have unit : G.eval 0 ≠ 0 := fun z => nd (dvd_iff_isRoot.mpr z)
  have all (a : K) : G.eval a ≠ 0 := by
    by_cases z : a = 0
    · simpa [z] using unit
    · intro h
      apply absent a z
      rw [fac,eval_mul,h,mul_zero]
  have deg := CubicDescentBounds.denominator_degree_zero all
  have cn : G.coeff 0 ≠ 0 := by simpa [coeff_zero_eq_eval_zero] using unit
  have c := eq_C_of_natDegree_eq_zero deg
  simp only [map_zero,sub_zero] at fac
  rw [c,mul_comm] at fac
  generalize e : P.rootMultiplicity 0 = n at fac
  have lc := congrArg leadingCoeff fac
  have d := congrArg natDegree fac
  simp [cn] at lc d
  rw [lc,d]
  exact fac

/-- The fibre polynomial for a finite value is N−bD. At a pole it is D.
If the entire fibre misses the chart, its actual polynomial is a monomial,
so all three homogenized factors lie at the marked source endpoints. -/
theorem missing_fibre_monomial (N D : Polynomial K) (dn : D ≠ 0)
    (nc : ∀ b : K, N-C b*D ≠ 0) (red : ∀ a : K, D.eval a = 0 → N.eval a ≠ 0)
    (b : Option K) (absent : ∀ a : K, a ≠ 0 →
      (if D.eval a = 0 then none else some (N.eval a / D.eval a)) ≠ b) :
    let F := pointFactor N D b
    F = C F.leadingCoeff * X^F.natDegree := by
  cases b with
  | none =>
    apply monomial_of_missing_preimages D dn
    intro a ha pole
    exact absent a ha (by simp [pole])
  | some b =>
    apply monomial_of_missing_preimages _ (nc b)
    intro a ha root
    have eqn : N.eval a = b*D.eval a := by simpa [sub_eq_zero] using root
    by_cases pole : D.eval a = 0
    · exact red a pole (by simpa [pole] using eqn)
    · exact absent a ha (by simp [pole,(div_eq_iff pole).mpr eqn])

end
end CubicComponentBalance
