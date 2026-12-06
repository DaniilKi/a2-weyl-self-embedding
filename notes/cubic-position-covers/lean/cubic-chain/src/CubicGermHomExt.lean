import AlgebraicAnalysis.Ore.Associativity

namespace CubicOreDescent
open AlgebraicAnalysis OreDivision OreAssociativity Polynomial

theorem normal_hom_ext {B R : Type*} [Ring B] [Ring R] (d : OreDivisionDerivation B)
    (f g : NormalOre d →+* R)
    (coeff : ∀ b, f (normalCoefficient d b) = g (normalCoefficient d b))
    (variable_eq : f (normalVariable d) = g (normalVariable d)) : f=g := by
  ext z
  obtain ⟨p,rfl⟩ := normalForm_surjective d z
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [normalForm_add,map_add,map_add,ha,hb]
  | monomial n b => rw [normalForm_monomial,map_mul,map_mul,map_pow,map_pow,coeff,variable_eq]

end CubicOreDescent
