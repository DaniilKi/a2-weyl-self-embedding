import DescentStandardWeylImage

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre AlgebraicAnalysis AlgebraicAnalysis.Weyl Polynomial
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K]

/-- Every element of the original presented Weyl algebra has a nonzero
right denominator and a numerator in the image of the endomorphism. -/
def weylBirational (φ : WeylAlg K 1 →ₐ[K] WeylAlg K 1) : Prop :=
  ∀ a, ∃ n d, φ d≠0 ∧ a*φ d=φ n

/-- Intrinsic right fractions are equivalent to equality of the two division
closures in any faithful division-ring embedding of the standard Weyl algebra. -/
theorem weylBirational_iff_division_image {L : Type*} [DivisionRing L] (j : WeylAlg K 1 →+* L)
    (inj : Function.Injective j) (φ : WeylAlg K 1 →ₐ[K] WeylAlg K 1) :
    weylBirational φ ↔ Subfield.closure (Set.range (j.comp φ.toRingHom))=Subfield.closure (Set.range j) := by
  let g := j.comp φ.toRingHom
  constructor
  · intro fractions
    apply le_antisymm
    · apply Subfield.closure_mono
      rintro _ ⟨v,rfl⟩
      exact ⟨φ v,rfl⟩
    · apply Subfield.closure_le.mpr
      rintro _ ⟨v,rfl⟩
      obtain ⟨n,d,live,eqn⟩ := fractions v
      have dne : g d≠0 := (map_ne_zero_iff _ inj).mpr live
      have rep : j v*g d=g n := (j.map_mul v (φ d)).symm.trans (congrArg j eqn)
      have ratio : g n/g d=j v := (div_eq_iff dne).mpr rep.symm
      rw [←ratio]
      exact Subfield.div_mem _ (Subfield.subset_closure ⟨n,rfl⟩) (Subfield.subset_closure ⟨d,rfl⟩)
  · intro div a
    let B := WeylAlg K 1
    let := BernsteinSymbol.isNoetherian_right K 1
    let op : B →ₗ[Bᵐᵒᵖ] Bᵐᵒᵖ := {
      toFun := MulOpposite.op
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    let : IsNoetherianRing Bᵐᵒᵖ := isNoetherian_of_surjective op (LinearMap.range_eq_top.mpr MulOpposite.op_surjective)
    have mem : j a ∈ Subfield.closure (Set.range (j.comp φ.toRingHom)) := by
      rw [div]; exact Subfield.subset_closure ⟨a,rfl⟩
    obtain ⟨n,d,live,rep⟩ := clear_noetherian_image g mem
    refine ⟨n,d,?_,?_⟩
    · intro dead; apply live; change j (φ d)=0; rw [dead,map_zero]
    · apply inj
      rw [map_mul]; exact rep

/-- The concrete affine division-ring boundary yields a genuine birational,
nonsurjective endomorphism of the standard presented Weyl algebra. -/
theorem standard_birational_countermodel (p q : Polynomial (Polynomial K))
    (unit : affineRowAt 0 q*affineRowAt 0 p-affineRowAt 0 p*affineRowAt 0 q=1)
    (bir : affineDivision (affineRowAt 0 p) (affineRowAt 0 q)=affineDivision (localCoordinate K 0) (localDerivative K 0))
    (missing : localDerivative K 0 ∉ affinePolynomialAlgebra (affineRowAt 0 p) (affineRowAt 0 q)) :
    ∃ φ : WeylAlg K 1 →ₐ[K] WeylAlg K 1, Function.Injective φ ∧ weylBirational φ ∧ ¬Function.Surjective φ := by
  obtain ⟨j,inj,constants,x,d⟩ := standard_affine_realization (K:=K)
  have image := presented_pair_image j _ _ constants x d
  obtain ⟨P,hp⟩ : affineRowAt 0 p ∈ j.range := image.symm ▸ affine_row_in_polynomial_algebra p
  obtain ⟨Q,hq⟩ : affineRowAt 0 q ∈ j.range := image.symm ▸ affine_row_in_polynomial_algebra q
  have br : Q*P-P*Q=1 := by apply inj; simpa only [map_sub,map_mul,map_one,hp,hq] using unit
  obtain ⟨φ,fi,px,qx⟩ := residue_pair_faithful K (B:=WeylAlg K 1) (AlgHom.id K _) P Q br
  let g := j.comp φ.toRingHom
  have scalar (k : K) : g (algebraMap K _ k)=affineConstants K k := by
    change j (φ (algebraMap K _ k))=_; rw [φ.commutes,constants]
  have gx : g (generator K 1 (.inl 0))=affineRowAt 0 p := (congrArg j px).trans hp
  have gd : g (generator K 1 (.inr 0))=affineRowAt 0 q := (congrArg j qx).trans hq
  have ring := presented_pair_image g _ _ scalar gx gd
  have div : Subfield.closure (Set.range g)=Subfield.closure (Set.range j) :=
    (division_of_presented_image g _ _ scalar gx gd).trans (bir.trans (division_of_presented_image j _ _ constants x d).symm)
  refine ⟨φ,fi,(weylBirational_iff_division_image j inj φ).2 div,?_⟩
  intro surj
  obtain ⟨v,h⟩ := surj (generator K 1 (.inr 0))
  apply missing
  rw [←ring]
  exact ⟨v,(congrArg j h).trans d⟩

/-- The sole external implication now speaks only about intrinsic right
fractions in the standard Weyl algebra over the actual geometric constants. -/
theorem original_cubic_no_regeneration_of_standard_birational
    (recover : let K := AlgebraicClosure BaseLine
      ∀ φ : WeylAlg K 1 →ₐ[K] WeylAlg K 1, weylBirational φ → Function.Surjective φ)
    (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3) :
    generatedOverParameter u (twistedMomentum u h)≠generatedOverParameter (embedChart P) (embedChart Q) := by
  apply cubic_no_regeneration_of_birational_weyl _ u h P Q unit degree
  intro K p q br eqn
  by_contra missing
  obtain ⟨φ,_,bir,no⟩ := standard_birational_countermodel p q br eqn missing
  exact no (recover φ bir)

#print axioms weylBirational_iff_division_image
#print axioms standard_birational_countermodel
#print axioms original_cubic_no_regeneration_of_standard_birational
end
end CubicDescentAssembly
