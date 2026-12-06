import CubicSourceExtension

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis OreDivision OreAssociativity CubicOreDescent PowerSeries CubicScaledOre CubicRamification
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

namespace SourceGerm
attribute [-instance] positionFieldComm
set_option maxHeartbeats 350000
variable (c : SourceGerm K)

private theorem local_coeff (m : ℕ) (b : positionField) :
    c.onOperators m (normalCoefficient _ b) = c.onPositions m b := oreLift_coefficient ..
private theorem local_var (m : ℕ) : c.onOperators m (normalVariable _) = changedDerivative m c.S c.T := oreLift_variable ..

private theorem germ_coeff (b : regularPositions) :
    oreLift _ (germTarget c.r c.a c.interior) (normalCoefficient _ b) =
      normalCoefficient _ (regularGerm c.r c.a c.interior b) := oreLift_coefficient ..
private theorem germ_var : oreLift _ (germTarget c.r c.a c.interior) (normalVariable _) = normalVariable _ :=
  oreLift_variable ..

private theorem transport_coeff (m : ℕ) (b : PowerSeries K) :
    transportRegular m c.S c.T c.ht c.st (normalCoefficient _ b) = seriesEmbedding m (b.subst c.T) :=
  oreLift_coefficient ..
private theorem transport_var (m : ℕ) :
    transportRegular m c.S c.T c.ht c.st (normalVariable _) = changedDerivative m c.S c.T := oreLift_variable ..

theorem extension_localizes (m : ℕ) : (c.onOperators m).comp extendChart =
    (transportRegular m c.S c.T c.ht c.st).comp (oreLift _ (germTarget c.r c.a c.interior)) := by
  apply normal_hom_ext
  · intro b
    rw [RingHom.comp_apply,RingHom.comp_apply,extendChart_coeff,c.local_coeff,c.germ_coeff,c.transport_coeff,c.onPositions_regular]
  · rw [RingHom.comp_apply,RingHom.comp_apply,extendChart_var,c.local_var,c.germ_var,c.transport_var]

theorem onOperators_regular (m : ℕ) (P : longitudinal) :
    c.onOperators m (extendChart (chartNormal P)) =
      transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P) :=
  DFunLike.congr_fun (c.extension_localizes m) (chartNormal P)

private def targetRow (u h : positionField) (p : Polynomial (targetPositions u)) : NormalOre sourceDerivation :=
  ∑ i ∈ Finset.range (p.natDegree+1),
    normalCoefficient sourceDerivation (Subfield.inclusion (targetPositions_le u.property) (p.coeff i))*(genericMomentum u h)^i

private theorem underlying_inclusion {D : Type*} [DivisionRing D] {E F : Subfield D} (h : E ≤ F) (a : E) :
    (Subfield.inclusion h a : D) = a := rfl

private theorem global_row (u h : positionField) (p : Polynomial (targetPositions u)) :
    globalEval (targetRow u h p) = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i := by
  unfold targetRow
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [globalEval.map_mul,globalEval.map_pow,global_momentum,globalEval_coeff]
  exact congrArg (fun a : Ambient => a*(twistedMomentum u h)^i) (underlying_inclusion (targetPositions_le u.property) (p.coeff i))

private theorem global_faithful : Function.Injective globalEval := by
  let : CharZero Ambient := charZero_of_injective_ringHom (chartScalar.comp (MvPolynomial.C : ℚ →+* A)).injective
  exact evaluate_faithful positionField genericDerivative genericPosition source_stable derivative_position_relation
    (fun _ ha => positions_commute ha (regularPositions_le regularInverse))

private theorem source_target_row (P : longitudinal) (u h : positionField)
    (hn : positionDerivative u ≠ 0) (target : embedChart P ∈ generatedOverParameter u (twistedMomentum u h)) :
    ∃ p : Polynomial (targetPositions u), extendChart (chartNormal P) = targetRow u h p := by
  obtain ⟨p,eqn⟩ := regular_twisted_expression P u.property h.property hn target
  exact ⟨p,global_faithful ((extendChart_realizes P).trans (eqn.trans (global_row u h p).symm))⟩

private theorem local_row (m : ℕ) (u h : positionField) (p : Polynomial (targetPositions u)) :
    c.onOperators m (targetRow u h p) =
      ∑ i ∈ Finset.range (p.natDegree+1), c.onPositions m (Subfield.inclusion (targetPositions_le u.property) (p.coeff i)) *
        ((c.onPositions m (sourceDerivation u))⁻¹*(changedDerivative m c.S c.T+c.onPositions m h))^i := by
  unfold targetRow
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,c.local_momentum,c.local_coeff]

/-- A prescribed global expression uses the same polynomial in every local
chart, so vanishing orders at different points concern a single coefficient. -/
theorem realize_prescribed_row (m : ℕ) (P : longitudinal) (u h : positionField)
    (p : Polynomial (targetPositions u))
    (row : embedChart P = ∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i) :
    transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P) =
      ∑ i ∈ Finset.range (p.natDegree+1), c.onPositions m (Subfield.inclusion (targetPositions_le u.property) (p.coeff i)) *
        (c.onOperators m (genericMomentum u h))^i := by
  have eqn := global_faithful ((extendChart_realizes P).trans (row.trans (global_row u h p).symm))
  rw [← c.onOperators_regular,eqn,c.local_row,c.local_momentum]

theorem realized_twisted_expression (m : ℕ) (P : longitudinal) (u h : positionField)
    (hn : positionDerivative u ≠ 0) (target : embedChart P ∈ generatedOverParameter u (twistedMomentum u h)) :
    ∃ p : Polynomial (targetPositions u), transportRegular m c.S c.T c.ht c.st (operatorGerm c.r c.a c.interior P) =
      ∑ i ∈ Finset.range (p.natDegree+1), c.onPositions m (Subfield.inclusion (targetPositions_le u.property) (p.coeff i)) *
        ((c.onPositions m (sourceDerivation u))⁻¹*(changedDerivative m c.S c.T+c.onPositions m h))^i := by
  obtain ⟨p,eqn⟩ := source_target_row P u h hn target
  exact ⟨p,(c.onOperators_regular m P).symm.trans ((congrArg (c.onOperators m) eqn).trans (c.local_row m u h p))⟩

end SourceGerm
end
end CubicComponentBalance.Chart

