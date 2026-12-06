import DescentRamifiedOrdinaryAction

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre AlgebraicAnalysis OreDivision OreAssociativity Polynomial
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

def ramifiedRowAt (c : SourceGerm K) (u h : positionField) (b : K) (e : ℕ) (he : e≠0)
    (F : RatFunc K) (op : Polynomial (Polynomial K)) : LocalDivision K 0 :=
  op.eval₂ ((ramifiedScalar b e he 0).comp targetPolynomial) (ramifiedOrdinary c u h b e he 0 F)

/-- Common polynomial normal forms for the actual physical algebra, with a
faithful simple-sheet evaluation and actual pullback to every finite ramified
sheet. A single rational F and a single polynomial represent each row. -/
theorem faithful_affine_ramified_rows [IsAlgClosed K] {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (hn : positionDerivative u≠0) :
    let v := positionLineEquiv u
    let N := v.num.map (baseValue r hr)
    let D := v.denom.map (baseValue r hr)
    0 < max v.num.natDegree v.denom.natDegree →
    (∀ b : K, ∃ a : K, a≠0 ∧ fibreValue N D a=some b ∧ fibreIndex N D a=1) →
    ∃ (F : RatFunc K) (Γ : NormalOre sourceDerivation →+* LocalDivision K 0), Function.Injective Γ ∧
      Γ (chartSource (coefficient (x*y)))=seriesEmbedding 0 (PowerSeries.C r) ∧
      Γ (normalCoefficient sourceDerivation u)=localCoordinate K 0 ∧
      Γ (genericMomentum u h)=localDerivative K 0+finiteScalar 0 0 F ∧
      ∀ P : longitudinal, embedChart P ∈ generatedOverParameter u (twistedMomentum u h) →
        ∃ op : Polynomial (Polynomial K), Γ (chartSource P)=affineRowAt 0 op ∧
          ∀ (c : SourceGerm K) (b : K) (e : ℕ) (he : e≠0), c.r=r →
            meromorphicGerm c.onRegular c.onRegular_injective u=series K (PowerSeries.C b+PowerSeries.X^e) →
            c.onOperators 0 (chartSource P)=ramifiedRowAt c u h b e he F op := by
  classical
  intro v N D pos simple
  obtain ⟨F,cs,φ,coordinates,regular,rows⟩ := physical_common_finite_rows hr u h hn pos simple
  obtain ⟨Γ,inj,fixed,mom⟩ := faithful_shifted_source (cs 0) u h hn 0 (finiteExpansion 0 F) (coordinates 0).2 0
  refine ⟨F,Γ,inj,?_,?_,mom,?_⟩
  · rw [chart_source_parameter,fixed,(cs 0).base_constant,(coordinates 0).1]
  · rw [fixed]
    have E := congrArg (meromorphicLocal 0) (coordinates 0).2
    rw [meromorphicGerm_at,meromorphic_series,map_zero,zero_add] at E
    exact E
  · intro P member
    obtain ⟨t,rep,vals⟩ := rows P member
    choose G spec using fun i => coefficient_on_all_finite_sheets hr u (position_transcendental u pos) (t.coeff i)
    obtain ⟨R,normal⟩ := ordinary_row_for_shift F G t.natDegree
    have simpleCoeff (i : ℕ) (b : K) : (cs b).onPositions 0 (Subfield.inclusion (targetPositions_le u.property) (t.coeff i))=
        finiteScalar b 0 (G i) := by
      have E := spec i (cs b) b 1 one_ne_zero (coordinates b).1 (by simpa only [pow_one] using (coordinates b).2) 0
      rw [ramifiedExpansion_one] at E; exact E
    have ordinary (b : K) : R.eval₂ (finiteScalar b 0) (localDerivative K 0)=φ b P := by
      rw [normal 0 _ _ (fun f => finite_scalar_derivative f b 0),vals,eval₂_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [←simpleCoeff i b]; rfl
    obtain ⟨op,eqn⟩ := polynomial_row_of_finite_regular R (fun b => by
      rw [eval₂_map]; change R.eval₂ (finiteScalar b 0) (localDerivative K 0) ∈ _; rw [ordinary]; exact regular b P)
    refine ⟨op,?_,?_⟩
    · rw [affineRowAt,←eval₂_map,eqn,normal 0 _ _ (fun f => finite_scalar_derivative f 0 0),
        prescribed_row_in_source P u h t rep,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,map_pow,fixed,mom,simpleCoeff]; rfl
    · intro c b e he cr coord
      rw [ramifiedRowAt,←eval₂_map,eqn,normal 0 _ _ (ramified_scalar_derivative c u h hn b e he coord 0 F),
        prescribed_row_in_source P u h t rep,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,map_pow,show c.onOperators 0 (normalCoefficient _ _)=c.onPositions 0 _ from oreLift_coefficient ..,
        spec i c b e he cr coord 0,ramifiedOrdinary,sub_add_cancel]
      rfl

#print axioms faithful_affine_ramified_rows
end
end CubicDescentAssembly
