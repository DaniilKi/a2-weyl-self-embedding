import RankTwo
import AlgebraicAnalysis.Weyl.Domain
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.RingTheory.OreLocalization.Ring

/-! The classical right quotient division ring of the actual complex Weyl
algebra and the unique extension on fractions of RankTwo.phi. -/
namespace RankTwo.Fractions
open AlgebraicAnalysis OreLocalization MulOpposite nonZeroDivisors
noncomputable section

/-- The two-column map (a,b) ↦ ar+bs has a kernel. For nonzero s
a nonzero kernel vector gives a common denominator. -/
private theorem ore_nonempty (R : Type*) [Ring R] [IsDomain R] [StrongRankCondition R] :
    Nonempty (OreSet R⁰) := by
  apply nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro r s
  by_contra! hn
  let f : (Fin 2 → R) →ₗ[R] (Fin 1 → R) :=
    { toFun := fun a _ => a 0*r + a 1*(s : R)
      map_add' := fun a b => by ext; simp [add_mul]; abel
      map_smul' := fun c a => by ext; simp [mul_add,mul_assoc] }
  apply (strongRankCondition_iff_succ R).mp inferInstance 1 f
  intro a b h
  have eqn := congrFun h 0
  change a 0*r + a 1*(s : R) = b 0*r + b 1*(s : R) at eqn
  have rel : (a 0-b 0)*r = (b 1-a 1)*(s : R) := by
    rw [sub_mul,sub_mul,sub_eq_sub_iff_add_eq_add]
    simpa [add_comm,add_left_comm,add_assoc] using eqn
  have h0 : a 0-b 0 = 0 := by
    by_contra hne
    exact hn (b 1-a 1) ⟨_,mem_nonZeroDivisors_iff_ne_zero.mpr hne⟩ rel
  have h1 : b 1-a 1 = 0 := by
    rw [h0,zero_mul] at rel
    exact (mul_eq_zero.mp rel.symm).resolve_right (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
  funext i
  fin_cases i
  · exact sub_eq_zero.mp h0
  · exact (sub_eq_zero.mp h1).symm

private instance ore : OreSet (Wᵐᵒᵖ)⁰ := by
  letI := Weyl.BernsteinSymbol.isNoetherian_right ℂ 2
  let f : W →ₗ[Wᵐᵒᵖ] Wᵐᵒᵖ :=
    { toFun := op, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  letI : IsNoetherianRing Wᵐᵒᵖ :=
    isNoetherian_of_surjective f (LinearMap.range_eq_top.mpr op_surjective)
  exact (ore_nonempty _).some

abbrev LeftFractions := OreLocalization (Wᵐᵒᵖ)⁰ Wᵐᵒᵖ
abbrev F := LeftFractionsᵐᵒᵖ

noncomputable instance fractionDivisionRing : DivisionRing F :=
  inferInstanceAs (DivisionRing LeftFractionsᵐᵒᵖ)

private abbrev num : Wᵐᵒᵖ →+* LeftFractions := numeratorRingHom

/-- The polynomial Weyl operators inside their right fractions. -/
def ofWeyl : W →+* F := num.op.comp (RingEquiv.opOp W).toRingHom

private def imageNumerator : Wᵐᵒᵖ →+* LeftFractions := num.comp phi.toRingHom.op

private theorem imageNumerator_injective : Function.Injective imageNumerator := by
  letI := Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
  exact imageNumerator.injective

private def imageDenominator : (Wᵐᵒᵖ)⁰ →* LeftFractionsˣ :=
  Units.liftRight (imageNumerator.toMonoidHom.comp (Wᵐᵒᵖ)⁰.subtype)
    (fun s => Units.mk0 (imageNumerator s)
      (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
        (imageNumerator_injective (h.trans imageNumerator.map_zero.symm)))) (fun _ => rfl)

private def fractionMapOp : LeftFractions →+* LeftFractions :=
  universalHom imageNumerator imageDenominator (fun _ => rfl)

/-- The scalar inclusion for the image division ring is this injective map. -/
def phiFraction : F →+* F := fractionMapOp.op

theorem phiFraction_injective : Function.Injective phiFraction := phiFraction.injective

theorem phiFraction_extends (x : W) : phiFraction (ofWeyl x) = ofWeyl (phi x) := by
  apply unop_injective
  exact universalHom_commutes imageNumerator imageDenominator (fun _ => rfl) (r := op x)

/-- The element Z in the right basis, in the original coordinates.
Here V = -3r ∂y, so r³ ∂y = -r² V/3. -/
def fibreZ : F :=
  let x := ofWeyl posX
  let q := ofWeyl posQ
  let y := 2 - 3*x*q
  let r := x*y
  let V := 3*x^2 * ofWeyl (gen (.inr 0)) + (2-6*x*q) * ofWeyl (gen (.inr 1))
  let b := 1 - 15*y^2/4 + 9*y^3/8 - 99*y^2*(y-2)^2/32
  let H := b - r^2*V/3 - r^3*y⁻¹/2
  y⁻¹ * (H^2-1)

#print axioms phiFraction_extends
end
end RankTwo.Fractions
