import CubicLongitudinalDescent

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis OreDivision OreAssociativity Polynomial
noncomputable section

def coefficientDerivation : OreDivisionDerivation regularPositions where
  toFun a := ⟨positionDerivative a,derivative_regular a a.property⟩
  map_zero' := by apply Subtype.ext; simp [positionDerivative]
  map_add' a b := by apply Subtype.ext; change genericDerivative*(_+_)-(_+_)*genericDerivative = _+_; unfold positionDerivative; noncomm_ring
  leibniz' a b := by apply Subtype.ext; change genericDerivative*(_*_)-(_*_)*genericDerivative = _*_+_*_; unfold positionDerivative; noncomm_ring

def regularAmbient : OreAmbient regularPositions Ambient coefficientDerivation where
  embed := regularPositions.subtype
  x := genericDerivative
  relation a := by change genericDerivative*a = a*genericDerivative+(genericDerivative*a-a*genericDerivative); abel

def evaluateChart := oreLift coefficientDerivation regularAmbient

theorem evaluateChart_normal (p : Polynomial regularPositions) : evaluateChart (normalForm _ p) =
    ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*genericDerivative^i := by
  rw [evaluateChart,oreLift_normalForm,OreAmbient.eval,Polynomial.sum_over_range _ (by simp)]
  rfl

theorem evaluateChart_injective : Function.Injective evaluateChart := by
  let : CharZero Ambient := charZero_of_injective_ringHom (chartScalar.comp (MvPolynomial.C : ℚ →+* A)).injective
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨p,rfl⟩ := normalForm_surjective _ z
  by_contra! nz
  have hp : p ≠ 0 := fun e => nz (by rw [e,normalForm_zero])
  let t := genericPosition
  have ht : t ∈ positionField := regularPositions_le regularInverse
  have H := congrArg (CubicPrincipalCoefficient.diff t p.natDegree) hz
  rw [evaluateChart_normal,CubicPrincipalCoefficient.principal t genericDerivative 1 derivative_position_relation
    (show CubicPrincipalCoefficient.bracket t 1 = 0 by change 1*t-t*1=0; simp) _
    (fun i => sub_eq_zero.mpr (positions_commute (regularPositions_le (p.coeff i).property) ht).eq),
    map_zero,one_pow,nsmul_eq_mul,mul_one] at H
  have lead : (p.coeff p.natDegree : Ambient) ≠ 0 := fun e => (leadingCoeff_ne_zero.mpr hp) (Subtype.ext e)
  exact mul_ne_zero lead (by exact_mod_cast Nat.factorial_ne_zero p.natDegree) H

private theorem in_range (P : longitudinal) : embedChart P ∈ evaluateChart.range := by
  have incl : longitudinalRing ≤ evaluateChart.range := by
    apply Subring.closure_le.mpr
    rintro a (rfl | ha)
    · exact ⟨normalVariable _,oreLift_variable ..⟩
    · exact ⟨normalCoefficient _ (⟨a,ha⟩ : regularPositions),oreLift_coefficient ..⟩
  exact incl (longitudinal_regular P)

private def chartRangeEquiv : NormalOre coefficientDerivation ≃+* evaluateChart.range :=
  RingEquiv.ofLeftInverse (Function.leftInverse_invFun evaluateChart_injective)

def chartNormal : longitudinal →+* NormalOre coefficientDerivation :=
  chartRangeEquiv.symm.toRingHom.comp (embedChart.codRestrict evaluateChart.range in_range)

theorem chartNormal_realizes (P : longitudinal) : evaluateChart (chartNormal P) = embedChart P := by
  exact congrArg Subtype.val (chartRangeEquiv.apply_symm_apply ⟨embedChart P,in_range P⟩)

end
end CubicComponentBalance.Chart

