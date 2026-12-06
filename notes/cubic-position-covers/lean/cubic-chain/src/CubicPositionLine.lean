import CubicPencilField
import CubicTwistedIntersection
import Mathlib.FieldTheory.RatFunc.IntermediateField

namespace CubicComponentBalance.Chart
open Polynomial MvPolynomial
noncomputable section

abbrev BaseLine := RatFunc ℚ
abbrev SourceLine := RatFunc BaseLine

private def basePoly : MvPolynomial (Fin 1) ℚ →+* BaseLine :=
  (algebraMap (Polynomial ℚ) BaseLine).comp (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingHom

def linePolynomials : A →+* SourceLine :=
  (algebraMap (Polynomial BaseLine) SourceLine).comp
    ((Polynomial.mapRingHom basePoly).comp (MvPolynomial.finSuccEquiv ℚ 1).toRingHom)

theorem linePolynomials_injective : Function.Injective linePolynomials := by
  have bi : Function.Injective basePoly := by
    intro a b h
    exact (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).injective ((RatFunc.algebraMap_injective ℚ) h)
  intro a b h
  apply (MvPolynomial.finSuccEquiv ℚ 1).injective
  exact Polynomial.map_injective basePoly bi ((RatFunc.algebraMap_injective BaseLine) h)

private theorem line_rat (a : ℚ) : RatFunc.C (RatFunc.C a : BaseLine) = (a : SourceLine) :=
  DFunLike.congr_fun (Subsingleton.elim ((RatFunc.C (K := BaseLine)).comp (RatFunc.C (K := ℚ))) (Rat.castHom SourceLine)) a

theorem line_parameter : linePolynomials x = RatFunc.X := by
  change algebraMap (Polynomial BaseLine) SourceLine (((MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X 0)).map basePoly) = _
  rw [MvPolynomial.finSuccEquiv_X_zero,Polynomial.map_X,RatFunc.algebraMap_X]

theorem line_base : linePolynomials q = RatFunc.C (RatFunc.X : BaseLine) := by
  change algebraMap (Polynomial BaseLine) SourceLine (((MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X (0 : Fin 1).succ)).map basePoly) = _
  rw [MvPolynomial.finSuccEquiv_X_succ,Polynomial.map_C,RatFunc.algebraMap_C]
  simp [basePoly,MvPolynomial.uniqueAlgEquiv_apply]

private theorem ratFunc_span {K : Type*} [Field K] (F : Subfield (RatFunc K))
    (cx : RatFunc.X ∈ F) (cf : ∀ k : K, RatFunc.C k ∈ F) (v : RatFunc K) : v ∈ F := by
  have poly (p : Polynomial K) : algebraMap (Polynomial K) (RatFunc K) p ∈ F := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact F.add_mem ha hb
    | monomial j b => rw [RatFunc.algebraMap_monomial]; exact F.mul_mem (cf b) (F.pow_mem cx _)
  rw [← RatFunc.num_div_denom v]
  exact F.div_mem (poly _) (poly _)

def lineFractions : FractionRing A →+* SourceLine := IsFractionRing.lift linePolynomials_injective

theorem lineFractions_eval (a : A) : lineFractions (algebraMap A (FractionRing A) a) = linePolynomials a :=
  IsFractionRing.lift_algebraMap linePolynomials_injective a

theorem lineFractions_surjective : Function.Surjective lineFractions := by
  let F := lineFractions.fieldRange
  have gen (a : A) : linePolynomials a ∈ F := ⟨_,lineFractions_eval a⟩
  have xmem : RatFunc.X ∈ F := line_parameter ▸ gen x
  have rmem : (RatFunc.X : BaseLine) ∈ F.comap RatFunc.C := by
    change RatFunc.C (RatFunc.X : BaseLine) ∈ F
    rw [← line_base]; exact gen q
  intro v
  apply ratFunc_span F xmem _ v
  intro k
  apply ratFunc_span (F.comap RatFunc.C) rmem _ k
  intro a
  change RatFunc.C (RatFunc.C a : BaseLine) ∈ F
  rw [line_rat]; exact SubfieldClass.ratCast_mem F a

/-- The embedded field with base r and source parameter t is ℚ(r)(t). -/
def positionLineEquiv : positionField ≃+* SourceLine :=
  pencilFieldEquiv.symm.trans (RingEquiv.ofBijective lineFractions ⟨lineFractions.injective,lineFractions_surjective⟩)

theorem positionLine_coordinate (a : A) :
    positionLineEquiv (positionInclusion (pencil a)) = linePolynomials a := by
  rw [← pencilField_eval]
  exact (congrArg lineFractions (pencilFieldEquiv.symm_apply_apply _)).trans (lineFractions_eval a)

/-- Adjoining the rational base parameter and the target position is exactly
the intermediate field generated over ℚ(r) by the target function. -/
theorem target_line_field (v : SourceLine) :
    Subfield.closure ({RatFunc.C (RatFunc.X : BaseLine),v} : Set SourceLine) =
      (IntermediateField.adjoin BaseLine ({v} : Set SourceLine)).toSubfield := by
  let S := Subfield.closure ({RatFunc.C (RatFunc.X : BaseLine),v} : Set SourceLine)
  rw [IntermediateField.adjoin_toSubfield]
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    rintro z (rfl | rfl)
    · exact Subfield.subset_closure (Or.inl ⟨_,rfl⟩)
    · exact Subfield.subset_closure (Or.inr rfl)
  · apply Subfield.closure_le.mpr
    rintro z (⟨b,rfl⟩ | rfl)
    · change b ∈ S.comap RatFunc.C
      apply ratFunc_span _ _ _ b
      · exact Subfield.subset_closure (Set.mem_insert _ _)
      · intro a
        change RatFunc.C (RatFunc.C a : BaseLine) ∈ S
        rw [line_rat]; exact SubfieldClass.ratCast_mem S a
    · exact Subfield.subset_closure (Set.mem_insert_of_mem _ rfl)

theorem position_line_degree (u : positionField) :
    let v := positionLineEquiv u
    Module.finrank (IntermediateField.adjoin BaseLine ({v} : Set SourceLine)) SourceLine =
      max v.num.natDegree v.denom.natDegree :=
  RatFunc.finrank_eq_max_natDegree _

def embedLine : SourceLine →+* Ambient := positionField.subtype.comp positionLineEquiv.symm.toRingHom

theorem embedLine_base : embedLine (RatFunc.C (RatFunc.X : BaseLine)) = embedChart (coefficient (x*y)) := by
  rw [← line_base,← positionLine_coordinate]
  change ((positionLineEquiv.symm (positionLineEquiv _)) : positionField).val = _
  rw [positionLineEquiv.symm_apply_apply,pencil_q]
  exact (Subring.coe_inclusion regularPositions_le regularBase).trans rfl

/-- The target field in the Weyl division ring is the image of the simple
function-field extension base ℚ(r)(u) in the explicit source-line model. -/
theorem target_line_image (u : positionField) :
    (IntermediateField.adjoin BaseLine ({positionLineEquiv u} : Set SourceLine)).toSubfield.map embedLine =
      targetPositions u := by
  rw [← target_line_field,RingHom.map_field_closure]
  have id : embedLine (positionLineEquiv u) = u.val :=
    congrArg Subtype.val (positionLineEquiv.symm_apply_apply u)
  simp only [Set.image_insert_eq,Set.image_singleton,embedLine_base,id,targetPositions]

end
end CubicComponentBalance.Chart
