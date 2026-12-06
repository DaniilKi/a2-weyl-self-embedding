import DescentOriginalInverseFractions

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open AlgebraicAnalysis AlgebraicAnalysis.Weyl OreDivision OreAssociativity CubicOreDescent CubicRamification CubicScaledOre
noncomputable section
attribute [-instance] positionFieldComm

private theorem faithfulGlobal : Function.Injective globalEval := by
  let : CharZero Ambient := charZero_of_injective_ringHom (chartScalar.comp (MvPolynomial.C : ℚ →+* A)).injective
  exact evaluate_faithful positionField genericDerivative genericPosition source_stable derivative_position_relation
    (fun _ ha => positions_commute ha (regularPositions_le regularInverse))

theorem chart_source_parameter : chartSource (coefficient (x*y))=
    normalCoefficient sourceDerivation (positionInclusion regularBase) := by
  apply faithfulGlobal
  rw [chartSource,extendChart_realizes,globalEval_coeff]
  rfl

private theorem underlying_inclusion {D : Type*} [DivisionRing D] {E F : Subfield D} (h : E≤F) (a : E) :
    (Subfield.inclusion h a : D)=a := rfl

set_option maxHeartbeats 800000 in
/-- A prescribed target row is an identity before choosing any germ. -/
theorem prescribed_row_in_source (P : longitudinal) (u h : positionField) (p : Polynomial (targetPositions u))
    (row : embedChart P=∑ i ∈ Finset.range (p.natDegree+1), (p.coeff i : Ambient)*(twistedMomentum u h)^i) :
    chartSource P=∑ i ∈ Finset.range (p.natDegree+1),
      normalCoefficient sourceDerivation (Subfield.inclusion (targetPositions_le u.property) (p.coeff i))*(genericMomentum u h)^i := by
  apply faithfulGlobal
  rw [chartSource,extendChart_realizes,map_sum,row]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_pow,global_momentum,globalEval_coeff]
  exact congrArg (fun w : Ambient => w*(twistedMomentum u h)^i)
    (underlying_inclusion (targetPositions_le u.property) (p.coeff i)).symm

/-- On a simple sheet one can prescribe any meromorphic scalar in the target
momentum, while keeping every source coefficient and a faithful source action.
Regularity of a chosen row can then be checked by its other physical realization. -/
theorem faithful_shifted_source {K : Type*} [Field K] [CharZero K] (c : SourceGerm K)
    (u h : positionField) (hn : positionDerivative u≠0) (b : K) (τ : Meromorphic K)
    (coord : meromorphicGerm c.onRegular c.onRegular_injective u=series K (PowerSeries.C b+PowerSeries.X)) (m : ℕ) :
    ∃ Γ : NormalOre sourceDerivation →+* LocalDivision K m, Function.Injective Γ ∧
      (∀ a : positionField, Γ (normalCoefficient sourceDerivation a)=c.onPositions m a) ∧
      Γ (genericMomentum u h)=localDerivative K m+meromorphicLocal m τ := by
  let f := c.onPositions m
  let j := f (sourceDerivation u)
  let δ := j*meromorphicLocal m τ-f h
  have frac (a : positionField) :
      meromorphicLocal m (meromorphicGerm c.onRegular c.onRegular_injective a)=f a :=
    meromorphicGerm_at .. 
  have scalar (a : positionField) : Commute δ (f a) := by
    have H := (Commute.all (meromorphicGerm c.onRegular c.onRegular_injective (sourceDerivation u)*τ-
      meromorphicGerm c.onRegular c.onRegular_injective h) (meromorphicGerm c.onRegular c.onRegular_injective a)).map (meromorphicLocal m)
    simpa only [map_sub,map_mul,frac] using H
  let T : OreAmbient positionField (LocalDivision K m) sourceDerivation := {
    embed := f
    x := changedDerivative m c.S c.T+δ
    relation := fun a => by
      change (changedDerivative m c.S c.T+δ)*f a=f a*(changedDerivative m c.S c.T+δ)+f (sourceDerivation a)
      have H := (c.localTarget m).relation a
      change changedDerivative m c.S c.T*f a=f a*changedDerivative m c.S c.T+f (sourceDerivation a) at H
      rw [add_mul,mul_add,H,(scalar a).eq]
      abel }
  let Γ := oreLift sourceDerivation T
  let : CharZero (LocalDivision K m) := charZero_of_injective_ringHom (f:=(seriesEmbedding m).comp PowerSeries.C)
    ((seriesEmbedding_injective m).comp (PowerSeries.C_injective (R:=K)))
  let t : positionField := ⟨genericPosition,regularPositions_le regularInverse⟩
  have dt : sourceDerivation t=1 := Subtype.ext derivative_position_relation
  have inj : Function.Injective Γ := by
    apply oreLift_injective sourceDerivation T (f t) f.injective
    · have H := T.relation t
      rw [dt,map_one] at H
      exact sub_eq_iff_eq_add.mpr (H.trans (add_comm _ _))
    · intro a
      have comm : Commute a t := Subtype.ext (positions_commute a.property t.property).eq
      exact comm.map f
  refine ⟨Γ,inj,fun a => oreLift_coefficient ..,?_⟩
  have nz : j≠0 := (map_ne_zero_iff _ f.injective).mpr (fun dead => hn (congrArg Subtype.val dead))
  have jac : j=c.jacobian m := by
    simpa only [Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
      c.translated_jacobian m 1 u b (by simpa only [pow_one] using coord)
  have old : changedDerivative m c.S c.T=j*localDerivative K m := by rw [jac]; rfl
  change oreLift sourceDerivation T (normalCoefficient _ (sourceDerivation u)⁻¹*(normalVariable _+normalCoefficient _ h))=_
  rw [map_mul,map_add,oreLift_coefficient,oreLift_variable,oreLift_coefficient]
  change f (sourceDerivation u)⁻¹*(changedDerivative m c.S c.T+δ+f h)=_
  rw [map_inv₀,old]
  change j⁻¹*(j*localDerivative K m+(j*meromorphicLocal m τ-f h)+f h)=_
  rw [add_assoc,sub_add_cancel,←mul_add,inv_mul_cancel_left₀ nz]

#print axioms chart_source_parameter
#print axioms prescribed_row_in_source
#print axioms faithful_shifted_source
end
end CubicDescentAssembly
