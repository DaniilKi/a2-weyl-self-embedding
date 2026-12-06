import CubicCoveredEndpoints
import CubicMarkedFibres

namespace CubicComponentBalance.Chart.SourceGerm
open CubicRamification Polynomial Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem fibre_at_zero (F : Polynomial K) (fn : F ≠ 0) (cap : F.natDegree ≤ 3)
    (triple : F.rootMultiplicity 0 = 3) : ∃ c : K, c ≠ 0 ∧ F=C c*X^3 := by
  obtain ⟨G,fac,_⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd fn 0
  rw [triple,map_zero,sub_zero] at fac
  have gn : G ≠ 0 := fun z => fn (fac.trans (by simp [z]))
  have deg := congrArg natDegree fac
  rw [natDegree_mul (pow_ne_zero 3 X_ne_zero) gn,natDegree_X_pow] at deg
  have con := eq_C_of_natDegree_eq_zero (show G.natDegree=0 by omega)
  refine ⟨G.coeff 0,fun z => gn (con.trans (by simp [z])),?_⟩
  exact fac.trans ((congrArg (fun z => X^3*z) con).trans (mul_comm _ _))

/-- Over the original coefficient field, total ramification at both rational
endpoints supplies target fibres proportional to X³ and to 1. -/
theorem omitted_triple_fibres (N D : Polynomial K) (dn : D ≠ 0)
    (nc : ∀ b : K, N-C b*D ≠ 0) (degree : max N.natDegree D.natDegree = 3)
    (zero : fibreIndex N D 0 = 3) (inf : infinityIndex N D = 3) :
    (∃ b : Option K, ∃ c : K, c ≠ 0 ∧ pointFactor N D b=C c*X^3) ∧
    (∃ b : Option K, ∃ c : K, c ≠ 0 ∧ pointFactor N D b=C c) := by
  have dcap := (le_max_right N.natDegree D.natDegree).trans degree.le
  have ncap := (le_max_left N.natDegree D.natDegree).trans degree.le
  have cn (F : Polynomial K) (nz : F ≠ 0) (d : F.natDegree=0) :
      ∃ c : K, c ≠ 0 ∧ F=C c := by
    have eqn := eq_C_of_natDegree_eq_zero d
    exact ⟨_,fun z => nz (eqn.trans (by simp [z])),eqn⟩
  constructor
  · by_cases pole : D.eval 0 = 0
    · rw [fibreIndex,ite_eq_left pole] at zero
      exact ⟨none,fibre_at_zero D dn dcap zero⟩
    · rw [fibreIndex,ite_eq_right pole] at zero
      exact ⟨some _,fibre_at_zero _ (nc _) ((natDegree_sub_le _ _).trans
        ((max_le_max_left _ (natDegree_C_mul_le _ _)).trans degree.le)) zero⟩
  · unfold infinityIndex at inf
    split at inf
    · refine ⟨some 0,?_⟩
      simpa [pointFactor] using cn N (by simpa using nc 0) (by omega)
    · split at inf
      · exact ⟨none,cn D dn (by omega)⟩
      · exact ⟨some (N.leadingCoeff/D.leadingCoeff),cn (N-C (N.leadingCoeff/D.leadingCoeff)*D) (nc _) (by omega)⟩

end
end CubicComponentBalance.Chart.SourceGerm
