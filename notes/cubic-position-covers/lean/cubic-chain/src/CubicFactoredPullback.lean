import CubicMissingFibre
import Mathlib.Algebra.Polynomial.Homogenize

namespace CubicComponentBalance
open Polynomial Classical
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

/-- Substitution of a marked source coordinate [U:V] into the degree-d
homogenization of the fibre polynomial. -/
def homPullback (P : Polynomial K) (d : ℕ) (U V : Polynomial K) : Polynomial K :=
  MvPolynomial.eval₂Hom C ![U,V] (P.homogenize d)

/-- A fibre of degree d has a single list of d geometric source points.
The same list factors its homogeneous pullback at every marked coordinate. -/
theorem factored_fibre (d : ℕ) (P : Polynomial K) (pn : P ≠ 0) (le : P.natDegree ≤ d) :
    ∃ points : List (Option K), points.length = d ∧ points.count none = d-P.natDegree ∧
      (∀ a : K, points.count (some a) = P.rootMultiplicity a) ∧
      ∀ U V : Polynomial K, homPullback P d U V = C P.leadingCoeff * fibreProduct U V points := by
  induction d generalizing P with
  | zero =>
    have c := eq_C_of_natDegree_le_zero le
    refine ⟨[],rfl,by simp,?_,?_⟩
    · intro a
      have cn : P.coeff 0 ≠ 0 := fun z => pn (c.trans (by simp [z]))
      rw [c,rootMultiplicity_eq_zero (not_isRoot_C _ _ cn)]
      rfl
    · intro U V
      rw [c]
      simp [homPullback,fibreProduct]
  | succ d ih =>
    by_cases low : P.natDegree ≤ d
    · obtain ⟨xs,len,inf,mult,pull⟩ := ih P pn low
      refine ⟨none::xs,by simp [len],by simp [inf]; omega,fun a => by simp [mult],?_⟩
      intro U V
      have id := homogenize_mul P (1 : Polynomial K) low (show (1:Polynomial K).natDegree ≤ 1 by simp)
      rw [mul_one] at id
      unfold homPullback
      rw [id,map_mul]
      change homPullback P d U V * _ = _
      rw [pull]
      simp [homogenize_one,fibreProduct,pointFactor,mul_left_comm,mul_comm,mul_assoc]
    · have deg : P.natDegree=d+1 := by omega
      obtain ⟨a,rt⟩ := IsAlgClosed.exists_root P (by
        intro z
        have := natDegree_eq_zero_iff_degree_le_zero.mpr z.le
        omega)
      obtain ⟨Q,fac⟩ := dvd_iff_isRoot.mpr rt
      have qn : Q ≠ 0 := fun z => pn (fac.trans (by simp [z]))
      have qd : Q.natDegree=d := by
        have h := congrArg natDegree fac
        rw [natDegree_mul (X_sub_C_ne_zero _) qn,natDegree_X_sub_C,deg] at h
        omega
      have qlc : P.leadingCoeff=Q.leadingCoeff := by rw [fac,leadingCoeff_mul,leadingCoeff_X_sub_C,one_mul]
      obtain ⟨xs,len,inf,mult,pull⟩ := ih Q qn qd.le
      refine ⟨some a::xs,by simp [len],by simp [deg,inf,qd],?_,?_⟩
      · intro b
        rw [fac,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) qn),rootMultiplicity_X_sub_C]
        by_cases eq : b=a <;> simp [eq,Ne.symm,mult,add_comm]
      · intro U V
        have id := homogenize_mul (X-C a) Q (show (X-C a).natDegree ≤ 1 by simp) qd.le
        rw [Nat.add_comm 1 d] at id
        unfold homPullback
        rw [fac,id,map_mul,← fac,qlc]
        change _ * homPullback Q d U V = _
        rw [pull]
        simp [fibreProduct,pointFactor,mul_left_comm,mul_comm,mul_assoc]
end
end CubicComponentBalance
