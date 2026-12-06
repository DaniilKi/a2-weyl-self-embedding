import CubicPositionLine
import CubicLineSpecialization

namespace CubicComponentBalance.Chart
open Polynomial CubicRamification PowerSeries
attribute [-instance] positionFieldComm
noncomputable section

theorem position_transcendental (u : positionField)
    (deg : 0 < max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree) :
    Transcendental BaseLine (positionLineEquiv u) := by
  apply RatFunc.transcendental_of_ne_C
  intro con
  have H := ((positionLineEquiv u).eq_C_iff).mp con
  omega

def placeTarget (u : positionField) (tr : Transcendental BaseLine (positionLineEquiv u)) :
    RatFunc BaseLine →+* SourceLine :=
  (IntermediateField.adjoin BaseLine ({positionLineEquiv u} : Set SourceLine)).toSubfield.subtype.comp
    (RatFunc.algEquivOfTranscendental (positionLineEquiv u) tr).toRingHom

private theorem represented_in_line (u : positionField) (tr : Transcendental BaseLine (positionLineEquiv u))
    (y : SourceLine) (hy : y ∈ (IntermediateField.adjoin BaseLine ({positionLineEquiv u} : Set SourceLine)).toSubfield) :
    ∃ F, placeTarget u tr F = y := by
  let g := RatFunc.algEquivOfTranscendental (positionLineEquiv u) tr
  let v : IntermediateField.adjoin BaseLine ({positionLineEquiv u} : Set SourceLine) := ⟨y,hy⟩
  exact ⟨g.symm v,congrArg Subtype.val (g.apply_symm_apply v)⟩

private theorem recover_member {D E : Type*} [DivisionRing D] [DivisionRing E] (f : E →+* D)
    (S : Subfield E) (T : Subfield D) (h : S.map f = T) (z : D) (y : E) (hy : f y=z) (hz : z∈T) : y ∈ S := by
  have mem := (congrArg (fun U : Subfield D => z ∈ U) h).mpr hz
  obtain ⟨x,hx,H⟩ := mem
  exact f.injective (H.trans hy.symm) ▸ hx

private theorem line_eval_embeds (y : positionField) : embedLine (positionLineEquiv y) = y.val :=
  congrArg Subtype.val (positionLineEquiv.symm_apply_apply y)

private theorem image_inclusion {D : Type*} [DivisionRing D] (A B : Subfield D) (inc : A ≤ B) (x : A) :
    ((Subfield.inclusion inc x : B) : D) = x := rfl

private theorem target_member_on_line (u : positionField) (b : targetPositions u) :
    positionLineEquiv (Subfield.inclusion (targetPositions_le u.property) b) ∈
      (IntermediateField.adjoin BaseLine ({positionLineEquiv u} : Set SourceLine)).toSubfield := by
  let z := Subfield.inclusion (targetPositions_le u.property) b
  have hy : embedLine (positionLineEquiv z) = b.val :=
    (line_eval_embeds z).trans (image_inclusion _ _ (targetPositions_le u.property) b)
  exact recover_member embedLine _ _ (target_line_image u) b.val (positionLineEquiv z) hy b.property

private theorem unique_preimage {A D : Type*} [Field A] [Field D] (f : A →+* D) (y : D)
    (witness : ∃ a, f a=y) : ∃! a, f a=y := by
  obtain ⟨a,H⟩ := witness
  exact ⟨a,H,fun b h => f.injective (h.trans H.symm)⟩

/-- One reduced rational function on the target represents the given global
scalar, independently of all target values, source points, and coordinates. -/
theorem target_function_exists_unique (u : positionField) (tr : Transcendental BaseLine (positionLineEquiv u))
    (b : targetPositions u) :
    ∃! F : RatFunc BaseLine, placeTarget u tr F =
      positionLineEquiv (Subfield.inclusion (targetPositions_le u.property) b) :=
  unique_preimage _ _ (represented_in_line u tr _ (target_member_on_line u b))

namespace SourceGerm
variable {K : Type*} [Field K] [CharZero K]

private theorem target_poly_eval (c : SourceGerm K) (v : SourceLine) (p : Polynomial BaseLine) :
    c.lineGerm (Polynomial.aeval v p) =
      p.eval₂ (((series K).comp PowerSeries.C).comp (baseValue c.r c.generic)) (c.lineGerm v) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,eval₂_add,hp,hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,map_mul,map_pow,
      Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X]
    exact congrArg (fun x => x*(c.lineGerm v)^n) (c.lineGerm_base a)

theorem target_function_germ (c : SourceGerm K) (u : positionField)
    (tr : Transcendental BaseLine (positionLineEquiv u)) (b : targetPositions u) (F : RatFunc BaseLine)
    (rep : placeTarget u tr F = positionLineEquiv (Subfield.inclusion (targetPositions_le u.property) b)) :
    let M := meromorphicGerm c.onRegular c.onRegular_injective
    let coeff := ((series K).comp PowerSeries.C).comp (baseValue c.r c.generic)
    M (Subfield.inclusion (targetPositions_le u.property) b) = F.num.eval₂ coeff (M u) / F.denom.eval₂ coeff (M u) := by
  intro M coeff
  have ev (z : positionField) : c.lineGerm (positionLineEquiv z) = M z :=
    congrArg M (positionLineEquiv.symm_apply_apply z)
  rw [← ev,← rep]
  change c.lineGerm ((RatFunc.algEquivOfTranscendental (positionLineEquiv u) tr F : SourceLine)) = _
  rw [RatFunc.algEquivOfTranscendental_apply,map_div₀,c.target_poly_eval,c.target_poly_eval,ev]

end SourceGerm
end
end CubicComponentBalance.Chart
