import CubicRepresentedDescent

namespace CubicOreDescent
open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreDivision Polynomial
noncomputable section
variable {D : Type*} [DivisionRing D] [CharZero D]

/-- A finite transverse differential operator commuting with its coordinate has
transverse order zero, even when the coefficient ring is noncommutative. -/
theorem transverse_centralizer (C : Subring D) (T r : D)
    (stable : ∀ a ∈ C, T*a-a*T ∈ C) (unit : T*r-r*T = 1)
    (scalar : ∀ a ∈ C, Commute a r) {z : D}
    (finite : z ∈ Subring.closure (insert T (C : Set D))) (central : Commute z r) : z ∈ C := by
  let d : OreDivisionDerivation C := {
    toFun := fun a => ⟨T*a-a*T,stable _ a.property⟩
    map_zero' := by apply Subtype.ext; change T*0-0*T=0; simp
    map_add' := by intro a b; apply Subtype.ext; change T*(_+_)-(_+_)*T = _+_; noncomm_ring
    leibniz' := by intro a b; apply Subtype.ext; change T*(_*_)-(_*_)*T = _*_+_*_; noncomm_ring }
  let A : OreAmbient C D d := {
    embed := C.subtype
    x := T
    relation := fun a => by change T*a = a*T+(T*a-a*T); abel }
  let ev := oreLift d A
  have cover : Subring.closure (insert T (C : Set D)) ≤ ev.range := by
    apply Subring.closure_le.mpr
    rintro a (rfl | ha)
    · exact ⟨normalVariable _,oreLift_variable ..⟩
    · exact ⟨normalCoefficient _ (⟨a,ha⟩ : C),oreLift_coefficient ..⟩
  obtain ⟨s,hs⟩ := cover finite
  obtain ⟨p,rfl⟩ := normalForm_surjective _ s
  have repr : z = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : D)*T^i := by
    rw [← hs]
    change oreLift d A (normalForm d p) = _
    rw [oreLift_normalForm,OreAmbient.eval,Polynomial.sum_over_range _ (by simp)]
    rfl
  cases degree : p.natDegree with
  | zero => rw [repr]; simp [degree]
  | succ n =>
    have van (j : ℕ) : CubicPrincipalCoefficient.diff r (j+1) z = 0 := by
      induction j with
      | zero => exact sub_eq_zero.mpr central.eq
      | succ j ih => change CubicPrincipalCoefficient.bracket r _ = 0; rw [ih,map_zero]
    have H := van n
    rw [← degree,repr,CubicPrincipalCoefficient.principal r T 1 unit
      (show CubicPrincipalCoefficient.bracket r 1 = 0 by change 1*r-r*1=0; simp) _
      (fun i => sub_eq_zero.mpr (scalar _ (p.coeff i).property).eq),one_pow,nsmul_eq_mul,mul_one] at H
    have hp : p ≠ 0 := by rintro rfl; simp at degree
    have lead : (p.coeff p.natDegree : D) ≠ 0 := fun e => (leadingCoeff_ne_zero.mpr hp) (Subtype.ext e)
    exact (mul_ne_zero lead (by exact_mod_cast Nat.factorial_ne_zero p.natDegree) H).elim

end
end CubicOreDescent

