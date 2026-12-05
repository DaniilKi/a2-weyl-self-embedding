import TranslatedPowerBasis
import QuarticSymbolDegree
import Mathlib.Algebra.Module.Opposite
import Mathlib.Algebra.Module.RingHom

/-! §5 specialized to the actual quartic rational map. The noncommutative
data still required for a Weyl specialization are explicit hypotheses. -/
namespace RankTwo.QuarticTransfer
open Module PowerBasisTransfer
variable {K F J : Type*} [Field K] [CharZero K] [DivisionRing F] [DivisionRing J]

/-- Given the Ore symbol map, the quartic basis data, and the left dimension,
this gives the coefficient to subtract from any element outside the image. -/
theorem translated (p : K) (hp : p ≠ 0) (incl : J →+* F) :
    letI := Module.compHom F incl
    letI := Module.compHom F incl.op
    ∀ (s : Symbol F (RatFunc K))
    (_ : ∀ j : J, s.lead (incl j) ∈ IntermediateField.adjoin K {QuarticSymbol.value p})
    (b : Basis (Fin 4) Jᵐᵒᵖ F) (b0 : b 0 = 1)
    (bSym : ∀ i : Fin 4, s.lead (b i) = RatFunc.X ^ (i : ℕ))
    (_ : finrank J F = 4) (u : F) (_ : u ∉ Set.range incl),
    let h := u - incl (b.repr u 0).unop
    ∃ (br : Basis (Fin 4) Jᵐᵒᵖ F) (bl : Basis (Fin 4) J F),
      (∀ i, br i = h ^ (i : ℕ)) ∧ (∀ i, bl i = br i) := by
  let := Module.compHom F incl
  let := Module.compHom F incl.op
  intro s scalar b b0 bSym leftDim u hu
  let B := IntermediateField.adjoin K {QuarticSymbol.value p}
  let coeff : J →*₀ B :=
    { toFun := fun j => ⟨_,scalar j⟩
      map_one' := Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  let left : ScalarSymbol s J B :=
    { coeff := coeff
      map_smul := fun j x => s.lead.map_mul (incl j) x }
  let coeffR : Jᵐᵒᵖ →*₀ B :=
    { toFun := fun j => coeff j.unop
      map_one' := coeff.map_one
      map_zero' := coeff.map_zero
      map_mul' := fun x y => (coeff.map_mul y.unop x.unop).trans (mul_comm _ _) }
  let right : ScalarSymbol s Jᵐᵒᵖ B :=
    { coeff := coeffR
      map_smul := fun j x => (s.lead.map_mul x (incl j.unop)).trans (mul_comm _ _) }
  have hd : finrank B (RatFunc K) = 4 := (QuarticSymbol.degree_and_pole p hp).1
  let : Module.Finite B (RatFunc K) := Module.finite_of_finrank_pos (by omega)
  have prim := primitiveQuartic hd (QuarticSymbol.noIntermediate p hp)
  have outside : (RatFunc.X : RatFunc K) ∉ Set.range (algebraMap B (RatFunc K)) := by
    rintro ⟨a,ha⟩
    have hX : (RatFunc.X : RatFunc K) ∈ B := ha ▸ a.property
    have top : B = ⊤ := by
      apply top_unique
      rw [← RatFunc.adjoin_X (K := K)]
      exact IntermediateField.adjoin_simple_le_iff.mpr hX
    have hone : finrank B (RatFunc K) = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr top
    omega
  have hb : LinearIndependent B (fun i => s.lead (b i)) := by
    simpa only [bSym] using prim RatFunc.X outside
  have he : centered b u = u - incl (b.repr u 0).unop := by
    change u - b 0 * incl (b.repr u 0).unop = _
    rw [b0,one_mul]
  have hn : centered b u ≠ 0 := fun h =>
    hu ⟨_, (sub_eq_zero.mp (he ▸ h)).symm⟩
  simpa only [he] using translatedPowerBases s right left b hb b0
    (by simpa using leftDim.symm) prim u hn

#print axioms translated
end RankTwo.QuarticTransfer
