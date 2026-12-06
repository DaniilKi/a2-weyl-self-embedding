import FlatCentre
import CubicOreProduct

namespace BirationalBridge
open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreDivision Polynomial
noncomputable section
variable {R L : Type*} [CommRing R] [Field L]
variable (δ : OreDivisionDerivation R) (Δ : OreDivisionDerivation L) (i : R →+* L)
    (compat : ∀ a, i (δ a) = Δ (i a))

/-- Generic differential operators with coefficients from the regular chart. -/
def extendRegular : NormalOre δ →+* NormalOre Δ := oreLift δ
  { embed := (normalCoefficient Δ).comp i
    x := normalVariable Δ
    relation := fun a => by
      change normalVariable Δ * normalCoefficient Δ (i a) =
        normalCoefficient Δ (i a)*normalVariable Δ + normalCoefficient Δ (i (δ a))
      rw [normalVariable_mul_coefficient,compat] }

theorem extendRegular_normal (q : Polynomial R) :
    extendRegular δ Δ i compat (normalForm δ q) = normalForm Δ (q.map i) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [normalForm_add,map_add,Polynomial.map_add,normalForm_add,ha,hb]
  | monomial n a =>
    rw [Polynomial.map_monomial,normalForm_monomial,normalForm_monomial,map_mul,map_pow]
    unfold extendRegular
    rw [oreLift_coefficient,oreLift_variable]
    rfl

theorem normalOre_power_top (q : Polynomial L) (hq : q ≠ 0) (n : ℕ) :
    ∃ t : Polynomial L, normalForm Δ t = normalForm Δ q ^ n ∧
      t.natDegree = n*q.natDegree ∧ t.leadingCoeff = q.leadingCoeff^n := by
  induction n with
  | zero => exact ⟨1,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨t,te,td,tl⟩ := ih
    have tn : t ≠ 0 := fun h => (pow_ne_zero n (leadingCoeff_ne_zero.mpr hq)) (by simpa [h] using tl.symm)
    have top := CubicOreProduct.coefficient_top Δ t q tn hq
    have deg : (rightMul Δ t q).natDegree = t.natDegree+q.natDegree :=
      natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_of_degree_le (rightMul_degree_le Δ t q))
        (top ▸ mul_ne_zero (leadingCoeff_ne_zero.mpr tn) (leadingCoeff_ne_zero.mpr hq))
    refine ⟨rightMul Δ t q,by rw [normalForm_mul,te,pow_succ],by rw [deg,td,Nat.succ_mul],?_⟩
    rw [leadingCoeff,deg,top,tl,pow_succ]

/-- The coefficient of the highest derivative detects a ramification pole at
every positive power, including the residue characteristic. The scalar twist
is arbitrary in the fraction field. -/
theorem unit_jacobian_of_regular_power (inj : Function.Injective i) (b : R) (bn : b ≠ 0)
    (twist : L) (n : ℕ) (pos : 0<n)
    (regular : (normalForm Δ (monomial 1 (i b)⁻¹ + C twist))^n ∈
      (extendRegular δ Δ i compat).range) : IsUnit b := by
  let q : Polynomial L := monomial 1 (i b)⁻¹ + C twist
  have ib : i b ≠ 0 := fun h => bn (inj (h.trans i.map_zero.symm))
  have qc : q.coeff 1 = (i b)⁻¹ := by simp [q]
  have dn : q.natDegree = 1 :=
    natDegree_eq_of_le_of_coeff_ne_zero (by
      exact natDegree_add_le_of_degree_le (natDegree_monomial_le _) (by simp)) (qc ▸ inv_ne_zero ib)
  have ql : q.leadingCoeff = (i b)⁻¹ := by rwa [leadingCoeff,dn]
  obtain ⟨t,te,td,tl⟩ := normalOre_power_top Δ q (leadingCoeff_ne_zero.mp (ql ▸ inv_ne_zero ib)) n
  obtain ⟨op,ho⟩ := regular
  obtain ⟨v,rfl⟩ := normalForm_surjective δ op
  rw [extendRegular_normal] at ho
  have eqn : v.map i = t := normalForm_injective Δ (ho.trans te.symm)
  have coeff : i (v.coeff t.natDegree) = (i b)⁻¹^n := by
    rw [← coeff_map,eqn,← leadingCoeff,tl,ql]
  have one : b^n * v.coeff t.natDegree = 1 := inj (by
    rw [map_mul,map_pow,coeff,map_one,← mul_pow,mul_inv_cancel₀ ib,one_pow])
  exact (isUnit_pow_iff pos.ne').mp (IsUnit.of_mul_eq_one _ one)

/-- One-prime ramification obstruction. A birational flat polynomial centre
map makes its momentum coordinate regular in the physical chart; a vanishing
coordinate Jacobian then contradicts the verified highest coefficient. -/
theorem single_prime_jacobian_unit {k ι κ : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (inj : Function.Injective i) (b : R) (bn : b≠0) (g : L)
    (f : MvPolynomial ι k →ₐ[k] MvPolynomial κ k) (fi : Function.Injective f) (flat : f.toRingHom.Flat)
    (bir : ∀ x, ∃ a b, b ≠ 0 ∧ f a = f b*x)
    (chart : MvPolynomial κ k →+* NormalOre Δ) (momentum : κ)
    (pull : chart (MvPolynomial.X momentum) =
      (normalForm Δ (monomial 1 (i b)⁻¹ + C g))^p)
    (regC : ∀ c : k, chart (MvPolynomial.C c) ∈ (extendRegular δ Δ i compat).range)
    (regX : ∀ j : ι, chart (f (MvPolynomial.X j)) ∈ (extendRegular δ Δ i compat).range) :
    IsUnit b := by
  obtain ⟨q,he⟩ := flat_polynomial_surjective f fi flat bir (MvPolynomial.X momentum)
  apply unit_jacobian_of_regular_power δ Δ i compat inj b bn g p (Fact.out : p.Prime).pos
  rw [← pull, ← he]
  clear he
  induction q using MvPolynomial.induction_on with
  | C c => exact (show f (MvPolynomial.C c) = MvPolynomial.C c from f.commutes c) ▸ regC c
  | add a b ha hb => simpa only [map_add] using Subring.add_mem _ ha hb
  | mul_X a j h => simpa only [map_mul] using Subring.mul_mem _ h (regX j)

end
end BirationalBridge

#print axioms BirationalBridge.unit_jacobian_of_regular_power
#print axioms BirationalBridge.single_prime_jacobian_unit
