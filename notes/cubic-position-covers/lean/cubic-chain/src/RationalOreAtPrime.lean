import SamePairPullback
import Mathlib.Algebra.TrivSqZeroExt.Basic

namespace BirationalBridge
open AlgebraicAnalysis OreAssociativity OreDivision Polynomial
noncomputable section
variable {k : Type*} [Field k]

abbrev ratIncl (k : Type*) [Field k] := algebraMap k[X] (RatFunc k)

private def polyJet (k : Type*) [Field k] : k[X] →+* TrivSqZeroExt (RatFunc k) (RatFunc k) where
  toFun f := ⟨ratIncl k f,ratIncl k f.derivative⟩
  map_one' := by ext <;> simp [ratIncl]
  map_zero' := by ext <;> simp [ratIncl]
  map_add' a b := by
    apply TrivSqZeroExt.ext
    · exact map_add _ _ _
    · change ratIncl k (a+b).derivative=ratIncl k a.derivative+ratIncl k b.derivative
      rw [derivative_add,map_add]
  map_mul' a b := by
    apply TrivSqZeroExt.ext
    · exact map_mul _ _ _
    · change ratIncl k (a*b).derivative=ratIncl k a*ratIncl k b.derivative+ratIncl k a.derivative*ratIncl k b
      rw [derivative_mul,map_add,map_mul,map_mul]; ring

private theorem jet_unit (s : nonZeroDivisors k[X]) : IsUnit (polyJet k s) :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr
    (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
      (RatFunc.algebraMap_injective k (h.trans (ratIncl k).map_zero.symm))))

private def ratJet (k : Type*) [Field k] : RatFunc k →+* TrivSqZeroExt (RatFunc k) (RatFunc k) :=
  IsLocalization.lift (S := RatFunc k) (jet_unit (k := k))

private theorem jet_fst (t : RatFunc k) : (ratJet k t).fst=t := by
  let f := (TrivSqZeroExt.fstHom (RatFunc k) (RatFunc k) (RatFunc k)).toRingHom.comp (ratJet k)
  have eq : f=RingHom.id _ := by
    apply IsFractionRing.ringHom_ext (A := k[X])
    intro a
    change (ratJet k (ratIncl k a)).fst=ratIncl k a
    rw [ratJet,IsLocalization.lift_eq]; rfl
  exact DFunLike.congr_fun eq t

/-- Rational differentiation obtained by extending the polynomial first jet
to the fraction field. Works over every field, including characteristic p. -/
def ratOre (k : Type*) [Field k] : OreDivisionDerivation (RatFunc k) where
  toFun t := (ratJet k t).snd
  map_zero' := by simp
  map_add' a b := by simp
  leibniz' a b := by
    rw [map_mul,TrivSqZeroExt.snd_mul,jet_fst,jet_fst]
    change a*(ratJet k b).snd+(ratJet k a).snd*b=_
    ring

theorem ratOre_polynomial (a : k[X]) : ratOre k (ratIncl k a)=ratIncl k a.derivative := by
  change (ratJet k (ratIncl k a)).snd=_
  rw [ratJet,IsLocalization.lift_eq]; rfl

end
end BirationalBridge

#print axioms BirationalBridge.ratOre_polynomial
