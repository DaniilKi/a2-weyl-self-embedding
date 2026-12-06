import RationalOreAtPrime

namespace BirationalBridge
open AlgebraicAnalysis OreAssociativity OreDivision Polynomial
noncomputable section
variable {k : Type*} [Field k]

def ramifiedPosition (H : k[X]) : k[X] →+* RatFunc k := (ratIncl k).comp (compRingHom H)

def ramifiedMomentum (H : k[X]) (g : RatFunc k) : NormalOre (ratOre k) :=
  normalCoefficient _ (ratIncl k H.derivative)⁻¹ * normalVariable _ + normalCoefficient _ g

theorem momentum_normal_form (H : k[X]) (g : RatFunc k) :
    normalForm (ratOre k) (monomial 1 (ratIncl k H.derivative)⁻¹+C g)=ramifiedMomentum H g := by
  rw [normalForm_add,normalForm_monomial,normalForm_C,pow_one]; rfl

private theorem chain_rule (H q : k[X]) (hn : H.derivative≠0) :
    (ratIncl k H.derivative)⁻¹ * ratOre k (ramifiedPosition H q)=ramifiedPosition H q.derivative := by
  change _ * ratOre k (ratIncl k (q.comp H))=ratIncl k (q.derivative.comp H)
  rw [ratOre_polynomial,derivative_comp,map_mul,inv_mul_cancel_left₀
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr hn)]

private def ramifiedAmbient (H : k[X]) (hn : H.derivative≠0) (g : RatFunc k) :
    OreAmbient k[X] (NormalOre (ratOre k)) (polyDeriv k) where
  embed := (normalCoefficient _).comp (ramifiedPosition H)
  x := ramifiedMomentum H g
  relation q := by
    let c := normalCoefficient (ratOre k)
    let a := (ratIncl k H.derivative)⁻¹
    let z := ramifiedPosition H q
    let D := normalVariable (ratOre k)
    have az : c a*c z=c z*c a := ((Commute.all a z).map c).eq
    have gz : c g*c z=c z*c g := ((Commute.all g z).map c).eq
    have deriv : c a*c (ratOre k z)=c (ramifiedPosition H q.derivative) :=
      (c.map_mul ..).symm.trans (congrArg c (chain_rule H q hn))
    change (c a*D+c g)*c z=c z*(c a*D+c g)+c (ramifiedPosition H q.derivative)
    rw [add_mul,mul_assoc,show D*c z=c z*D+c (ratOre k z) from normalVariable_mul_coefficient ..,
      mul_add,←mul_assoc,az,deriv,gz,mul_add,mul_assoc]
    abel

/-- Substitution into ordinary Weyl operators as a homomorphism to the
normal-order differential algebra over the rational function field. -/
def ramifiedSubstitution (H : k[X]) (hn : H.derivative≠0) (g : RatFunc k) :
    IntegralWeyl k →+* NormalOre (ratOre k) := oreLift _ (ramifiedAmbient H hn g)

theorem ramifiedSubstitution_row (H : k[X]) (hn : H.derivative≠0) (g : RatFunc k) (q : k[X][X]) :
    ramifiedSubstitution H hn g (normalForm _ q)=
      q.eval₂ ((normalCoefficient _).comp (ramifiedPosition H)) (ramifiedMomentum H g) :=
  (oreLift_normalForm ..).trans (eval₂_eq_sum ..).symm

theorem ramifiedSubstitution_d (H : k[X]) (hn : H.derivative≠0) (g : RatFunc k) :
    ramifiedSubstitution H hn g (ordinaryLetters k 1)=ramifiedMomentum H g := oreLift_variable ..

theorem ramifiedSubstitution_c (H : k[X]) (hn : H.derivative≠0) (g : RatFunc k) (s : k) :
    ramifiedSubstitution H hn g (scalarLetter k s)=normalCoefficient _ (ratIncl k (C s)) := by
  change ramifiedSubstitution H hn g (normalCoefficient _ (C s))=_
  rw [ramifiedSubstitution,oreLift_coefficient]
  change normalCoefficient _ (ratIncl k ((C s).comp H))=_
  rw [C_comp]

/-- Every positive prime power exponent p is included. The coefficient of
the actual normal term at order n is the reciprocal Jacobian to power n. -/
theorem ramifiedSubstitution_power_top (H : k[X]) (hn : H.derivative≠0) (g : RatFunc k) (n : ℕ) :
    ∃ t : Polynomial (RatFunc k), normalForm (ratOre k) t=
      ramifiedSubstitution H hn g ((ordinaryLetters k 1)^n) ∧
      t.natDegree=n ∧ t.coeff n=(ratIncl k H.derivative)⁻¹^n := by
  let a := (ratIncl k H.derivative)⁻¹
  let q := monomial 1 a+C g
  have an : a≠0 := inv_ne_zero ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).mpr hn)
  have coeff : q.coeff 1=a := by simp [q]
  have dn : q.natDegree=1 := natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_add_le_of_degree_le (natDegree_monomial_le _) (by simp)) (coeff ▸ an)
  have lc : q.leadingCoeff=a := by rwa [leadingCoeff,dn]
  obtain ⟨t,eq,deg,top⟩ := normalOre_power_top (ratOre k) q (leadingCoeff_ne_zero.mp (lc ▸ an)) n
  rw [dn,mul_one] at deg
  refine ⟨t,?_,deg,?_⟩
  · rw [map_pow,ramifiedSubstitution_d,←momentum_normal_form]; exact eq
  · calc
      t.coeff n = t.leadingCoeff := by rw [leadingCoeff,deg]
      _ = _ := by simpa only [lc] using top

end
end BirationalBridge

#print axioms BirationalBridge.ramifiedSubstitution_row
#print axioms BirationalBridge.ramifiedSubstitution_power_top
