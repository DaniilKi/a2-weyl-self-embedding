import CubicRamifiedCoordinate
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.PowerSeries.Inverse

namespace CubicRamification
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def germ (a : K) (p : K[X]) : PowerSeries K := (p.comp (X+C a) : K[X])

omit [CharZero K] in
theorem germ_residue (a : K) (p : K[X]) :
    PowerSeries.constantCoeff (germ a p) = p.eval a := by
  rw [germ,constantCoeff_coe,coeff_zero_eq_eval_zero,eval_comp]; simp

omit [CharZero K] in
theorem germ_order (a : K) (p : K[X]) (hp : p ≠ 0) :
    (germ a p).order = p.rootMultiplicity a := by
  rw [rootMultiplicity_eq_natTrailingDegree,PowerSeries.order_eq_nat]
  have nz : p.comp (X+C a) ≠ 0 := by simpa only [ne_eq,comp_X_add_C_eq_zero_iff] using hp
  constructor
  · simpa [germ,coeff_coe] using Polynomial.coeff_natTrailingDegree_ne_zero.mpr nz
  · intro i hi
    exact (Polynomial.coeff_coe ..).trans (coeff_eq_zero_of_lt_natTrailingDegree hi)

/-- Every finite point of a nonconstant rational map with regular target value
has an invertible monomial coordinate. Its exponent is the actual multiplicity
of the target fibre polynomial. -/
theorem rational_monomial_coordinate (a : K) (p q : K[X]) (unit : q.eval a ≠ 0) :
    let value := p.eval a / q.eval a
    let fibre := p-C value*q
    let e := fibre.rootMultiplicity a
    let U := germ a p*(germ a q)⁻¹ - PowerSeries.C value
    fibre ≠ 0 →
    ∃ S T : PowerSeries K, ∃ c : K, c ≠ 0 ∧ PowerSeries.constantCoeff S = 0 ∧
      PowerSeries.coeff 1 S = 1 ∧ PowerSeries.constantCoeff T = 0 ∧
      S.subst T = PowerSeries.X ∧ T.subst S = PowerSeries.X ∧
      U.subst T = PowerSeries.C c * PowerSeries.X^e := by
  intro value fibre e U nonzero
  have root : fibre.IsRoot a := by simp [fibre,IsRoot,value,unit]
  have he : e ≠ 0 := ne_of_gt ((rootMultiplicity_pos nonzero).mpr root)
  have hq : PowerSeries.constantCoeff (germ a q) ≠ 0 := (germ_residue a q).symm ▸ unit
  have hqi : ((germ a q)⁻¹).order = 0 := by
    by_contra! hn
    exact inv_ne_zero hq (by simpa [PowerSeries.constantCoeff_inv] using PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp hn)
  have decomp : germ a fibre = germ a p - PowerSeries.C value*germ a q := by
    simp [germ,fibre,sub_comp,mul_comp]
  have eqn : U = germ a fibre*(germ a q)⁻¹ := by
    rw [decomp,sub_mul,mul_assoc,PowerSeries.mul_inv_cancel _ hq,mul_one]
  have ord : U.order = e := by rw [eqn,PowerSeries.order_mul,hqi,add_zero,germ_order a fibre nonzero]
  obtain ⟨S,T,hs,lin,ht,st,ts,uniform⟩ := monomial_coordinate U e he ord
  have nonzeroU : U ≠ 0 := fun h => by simp [h] at ord
  have lead := PowerSeries.coeff_order nonzeroU
  rw [ord,ENat.toNat_natCast] at lead
  exact ⟨S,T,_,lead,hs,lin,ht,st,ts,uniform⟩

/-- At a pole of a reduced rational map, the reciprocal target parameter has
ramification index equal to the multiplicity in the denominator. -/
theorem pole_monomial_coordinate (a : K) (p q : K[X]) (cop : IsCoprime p q)
    (pole : q.eval a = 0) (hq : q ≠ 0) :
    ∃ S T : PowerSeries K, ∃ c : K, c ≠ 0 ∧ PowerSeries.constantCoeff S = 0 ∧
      PowerSeries.coeff 1 S = 1 ∧ PowerSeries.constantCoeff T = 0 ∧
      S.subst T = PowerSeries.X ∧ T.subst S = PowerSeries.X ∧
      (germ a q*(germ a p)⁻¹).subst T = PowerSeries.C c * PowerSeries.X^(q.rootMultiplicity a) := by
  have hp : p.eval a ≠ 0 := by
    obtain ⟨r,s,h⟩ := cop
    intro hz
    have eqn := congrArg (Polynomial.eval a) h
    simp [hz,pole] at eqn
  simpa [pole,hq] using rational_monomial_coordinate a q p hp

end
end CubicRamification
