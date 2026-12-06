import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

namespace CubicRamification
open Polynomial
noncomputable section
variable {k K : Type*} [Field k] [Field K] [CharZero k] [CharZero K]

private theorem translated_cube_coeff (c a b : K) :
    (C c*(X-C a)^3+C b).coeff 2 = -3*c*a := by
  have h : C c*(X-C a)^3+C b =
      C c*X^3+C (-3*c*a)*X^2+C (3*c*a^2)*X+C (b-c*a^3) := by
    simp only [map_mul,map_pow,map_neg,map_sub,map_ofNat]; ring
  rw [h]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

/-- A cubic polynomial with a geometric triple fibre is a translated cube
over the original field. Its centre is determined by its quadratic coefficient. -/
theorem polynomial_triple_descends (ι : k →+* K) (P : Polynomial k) (degree : P.natDegree=3)
    (a b : K) (triple : ((P.map ι)-C b).rootMultiplicity a=3) :
    let s := -P.coeff 2/(3*P.leadingCoeff)
    ι s = a ∧ P=C P.leadingCoeff*(X-C s)^3+C (P.eval s) := by
  intro s
  let F := P.map ι - C b
  have deg : (P.map ι).natDegree=3 := (natDegree_map_eq_of_injective ι.injective _).trans degree
  have fd : F.natDegree=3 := (natDegree_sub_eq_left_of_natDegree_lt (by simp [deg])).trans deg
  have fn : F ≠ 0 := fun z => by simp [z] at fd
  obtain ⟨G,fac,_⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd fn a
  change F.rootMultiplicity a=3 at triple
  rw [triple] at fac
  have gn : G ≠ 0 := fun z => fn (fac.trans (by simp [z]))
  have d := congrArg natDegree fac
  rw [fd,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) gn,natDegree_pow,natDegree_X_sub_C] at d
  let c := G.coeff 0
  have con : G=C c := eq_C_of_natDegree_eq_zero (by omega)
  have eqn : P.map ι=C c*(X-C a)^3+C b := by
    apply sub_eq_iff_eq_add.mp
    exact fac.trans ((congrArg (fun z => (X-C a)^3*z) con).trans (mul_comm _ _))
  have fLead : F.leadingCoeff=(P.map ι).leadingCoeff := by
    rw [leadingCoeff,fd]
    change (P.map ι-C b).coeff 3=_
    rw [coeff_sub,coeff_C_of_ne_zero (by decide : (3:ℕ) ≠ 0),sub_zero,← deg,coeff_natDegree]
  have lc : ι P.leadingCoeff=c := by
    rw [← leadingCoeff_map_of_injective ι.injective,← fLead,fac,con,leadingCoeff_mul]
    simp
  have coeff := congrArg (fun H : Polynomial K => H.coeff 2) eqn
  simp only [coeff_map,translated_cube_coeff] at coeff
  have nz : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun z => by simp [z] at degree)
  have center : ι s=a := by
    dsimp [s]
    rw [map_div₀,map_neg,map_mul,map_ofNat ι 3,lc,coeff]
    have nonzero : c ≠ 0 := lc ▸ (map_ne_zero_iff ι ι.injective).mpr nz
    field_simp <;> ring
  refine ⟨center,Polynomial.map_injective ι ι.injective ?_⟩
  have val : ι (P.eval s)=b := by
    rw [← eval_map_apply,center,eqn]
    simp
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    map_C,map_C,map_C,map_X,center,lc,val,eqn]

end
end CubicRamification
