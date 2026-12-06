import CubicIrregularTwist
import CubicOreProduct
import AlgebraicAnalysis.Ore.RightHilbertBasis
import AlgebraicAnalysis.Ore.Noetherian
import Mathlib.RingTheory.OreLocalization.Ring
import Mathlib.RingTheory.PowerSeries.Ideal

namespace CubicScaledOre
open AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreDivision
open Polynomial OreLocalization MulOpposite nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K]

instance scaledDomain (m : ℕ) : IsDomain (Operators K m) := by
  let δ := scaled K m
  let : NoZeroDivisors (NormalOre δ) := ⟨by
    intro A B h
    by_contra! H
    obtain ⟨p,rfl⟩ := normalForm_surjective δ A
    obtain ⟨q,rfl⟩ := normalForm_surjective δ B
    have hp : p ≠ 0 := fun e => H.1 (by rw [e,normalForm_zero])
    have hq : q ≠ 0 := fun e => H.2 (by rw [e,normalForm_zero])
    have zero := normalForm_injective δ ((normalForm_mul δ p q).trans (h.trans (normalForm_zero δ).symm))
    have eqn := CubicOreProduct.coefficient_top δ p q hp hq
    rw [zero,Polynomial.coeff_zero] at eqn
    exact (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp) (Polynomial.leadingCoeff_ne_zero.mpr hq)) eqn.symm⟩
  exact NoZeroDivisors.to_isDomain (NormalOre δ)

private instance localOre (m : ℕ) : OreSet (Operators K m)ᵐᵒᵖ⁰ := by
  let : IsNoetherianRing (PowerSeries K)ᵐᵒᵖ :=
    isNoetherianRing_of_ringEquiv (PowerSeries K) (RingEquiv.toOpposite _)
  let := OreDerivationRightHilbertBasis.normalOre_op_isNoetherian_of_nontrivial (scaled K m)
  exact (OreRightIntersection.rightOreCondition_iff_nonempty_oreSet.mp
    (OreRightIntersection.rightOreCondition_of_isNoetherianRing (R := Operators K m))).some

/-- The local division ring contains regular operators and allows poles in z. -/
def LocalDivision (K : Type*) [Field K] (m : ℕ) :=
  (OreLocalization (Operators K m)ᵐᵒᵖ⁰ (Operators K m)ᵐᵒᵖ)ᵐᵒᵖ

instance (m : ℕ) : DivisionRing (LocalDivision K m) :=
  inferInstanceAs (DivisionRing (OreLocalization (Operators K m)ᵐᵒᵖ⁰ (Operators K m)ᵐᵒᵖ)ᵐᵒᵖ)

private abbrev numerator (K : Type*) [Field K] (m : ℕ) :
    (Operators K m)ᵐᵒᵖ →+* OreLocalization (Operators K m)ᵐᵒᵖ⁰ (Operators K m)ᵐᵒᵖ :=
  numeratorRingHom

def includeRegular (m : ℕ) : Operators K m →+* LocalDivision K m :=
  (numerator K m).op.comp (RingEquiv.opOp _).toRingHom

theorem includeRegular_injective (m : ℕ) : Function.Injective (includeRegular (K := K) m) := by
  intro a b eqn
  have h := congrArg MulOpposite.unop eqn
  apply MulOpposite.op_injective
  exact OreLocalization.numeratorHom_inj (R := (Operators K m)ᵐᵒᵖ) (S := (Operators K m)ᵐᵒᵖ⁰)
    (fun _ h => h.1) h

private def extensionNumerator (m : ℕ) (f : Operators K m →+* Operators K m) :=
  (numerator K m).comp f.op

private def extensionUnits (m : ℕ) (f : Operators K m →+* Operators K m) (hf : Function.Injective f) :
    (Operators K m)ᵐᵒᵖ⁰ →* (OreLocalization (Operators K m)ᵐᵒᵖ⁰ (Operators K m)ᵐᵒᵖ)ˣ := by
  let F := extensionNumerator m f
  have ni : Function.Injective (numerator K m) := OreLocalization.numeratorHom_inj (fun _ h => h.1)
  have inj : Function.Injective F := by
    intro u v h
    exact unop_injective (hf (congrArg MulOpposite.unop (ni h)))
  exact Units.liftRight (F.toMonoidHom.comp (Operators K m)ᵐᵒᵖ⁰.subtype)
    (fun t => Units.mk0 (F t) (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp t.property)
      (inj (h.trans F.map_zero.symm)))) (fun _ => rfl)

/-- Extend an injective regular operator substitution to right fractions. -/
def extendLocal (m : ℕ) (f : Operators K m →+* Operators K m) (hf : Function.Injective f) :
    LocalDivision K m →+* LocalDivision K m :=
  (OreLocalization.universalHom (extensionNumerator m f) (extensionUnits m f hf) (fun _ => rfl)).op

theorem extendLocal_regular (m : ℕ) (f : Operators K m →+* Operators K m) (hf : Function.Injective f)
    (u : Operators K m) : extendLocal m f hf (includeRegular m u) = includeRegular m (f u) := by
  apply unop_injective
  exact OreLocalization.universalHom_commutes (extensionNumerator m f) (extensionUnits m f hf)
    (fun _ => rfl) (r := op u)

end
end CubicScaledOre
