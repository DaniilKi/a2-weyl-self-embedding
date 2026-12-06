import SymbolComponents

/-! The polynomial image-symbol inclusion from the actual ordered PBW basis.
Taking maximal D order first permits the D symbol to be one. -/
namespace RankTwoAudit.ImageSymbol
open RankTwo RankTwo.Fractions RankTwo.LaurentChart
open RankTwoAudit ChartStencil FieldEvaluation NamedSymbols
open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.PBW
open AlgebraicAnalysis.Weyl.IteratedEquivalence
noncomputable section
open scoped Classical
local instance : Field CoefficientField := RatFunc.instField ℂ
local instance : Field ParameterField := RatFunc.instField CoefficientField
local instance : Field SymbolField := RatFunc.instField ParameterField

abbrev Key := PhaseVar 2 →₀ ℕ
private abbrev iR (u : Key) := u (.inl 0)
private abbrev iT (u : Key) := u (.inl 1)
private abbrev iD (u : Key) := u (.inr 0)
private abbrev iS (u : Key) := u (.inr 1)
private abbrev rSymbol := NamedSymbols.R
private abbrev st := (B0/(5184*rSymbol))
private abbrev ss := (rSymbol^(-2:ℤ)*P0)

private theorem zeroAt (g : Degree) : WAt (0:W) g 0 := by
  change At (normalAdd 0) g 0
  simp [At]

private theorem powerAt {w g s} (h : WAt w g s) (n : ℕ) : WAt (w^n) (n • g) (s^n) := by
  induction n with
  | zero =>
    simpa [deg,cplx,show (toLex (0,0) : Degree) = 0 from rfl] using constant 1
  | succ n ih => simpa only [pow_succ,succ_nsmul] using WAt.mul ih h

private theorem sumAt {ι : Type*} (I : Finset ι) (f : ι → W) (g : Degree) (s : ι → SymbolField)
    (h : ∀ i ∈ I, WAt (f i) g (s i)) : WAt (∑ i ∈ I, f i) g (∑ i ∈ I,s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using zeroAt g
  | @insert a I ha ih =>
    simpa [Finset.sum_insert,ha] using WAt.add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

private theorem pbw (u : Key) :
    presentedPBWBasis ℂ 2 u = posQ^iT u*momZ^iS u*posX^iR u*momP^iD u := by
  rw [presentedPBWBasis_apply]
  simp only [presentedOrderedMonomial,map_mul,map_one,map_pow,presentedCoordinate,presentedMomentum,
    previousWeylEmbedding_generator,one_mul]
  rfl

private theorem image_R : phi posX=Rw := by
  rw [phi_x,Rw,Yw,Algebra.smul_def,Algebra.smul_def,
    show algebraMap ℂ W 2 = 2 from map_natCast _ 2, show algebraMap ℂ W 3 = 3 from map_natCast _ 3,
    mul_one,mul_assoc (3:W)]
private theorem image_Q : phi posQ=newQ := by rw [phi,AlgebraicAnalysis.Weyl.Universal.freeWeylLift_generator]; rfl
private theorem image_Z : phi momZ=newZ := by rw [phi,AlgebraicAnalysis.Weyl.Universal.freeWeylLift_generator]; rfl
private theorem image_P : phi momP=newP := by rw [phi,AlgebraicAnalysis.Weyl.Universal.freeWeylLift_generator]; rfl

private def degree (u : Key) : Degree :=
  iT u • deg 3 + iS u • deg 2 + iR u • deg 0 + iD u • (toLex (1,0) : Degree)
private def pack (u : Key) (c : ℂ) : Polynomial (Polynomial (Polynomial ℂ)) :=
  Polynomial.monomial (iT u) (Polynomial.monomial (iS u) (Polynomial.monomial (iR u) c))
private abbrev val (u : Key) (c : ℂ) := GradedLeading.outputPolynomial (pack u c)

private theorem packed (u : Key) (c : ℂ) :
    val u c = cplx c * (st^iT u * ss^iS u * rSymbol^iR u) := by
  let mid : Polynomial (Polynomial ℂ) →+* ParameterField :=
    (Polynomial.aeval (R := CoefficientField) (FieldEvaluation.p/RatFunc.C (FieldEvaluation.r^2))).toRingHom.comp
      (Polynomial.mapRingHom (algebraMap (Polynomial ℂ) CoefficientField))
  change (Polynomial.aeval (R := ParameterField) (B0/RatFunc.C (5184*RatFunc.C FieldEvaluation.r)))
    (Polynomial.map mid (pack u c)) = _
  simp only [pack,Polynomial.map_monomial,Polynomial.aeval_monomial,mid,RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe,Polynomial.coe_mapRingHom,
    RatFunc.algebraMap_eq_C,map_div₀,map_pow,map_mul]
  rw [show RatFunc.C (5184:ParameterField)=5184 from map_natCast _ 5184]
  rw [show algebraMap (Polynomial ℂ) CoefficientField (Polynomial.monomial (iR u) c) =
    RatFunc.C c * FieldEvaluation.r^iR u by
      rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]]
  simp [rSymbol,NamedSymbols.R,cplx,ss,st,P0,div_eq_mul_inv,map_mul,map_pow] <;> ring

private theorem termAt (tAt : WAt newQ (deg 3) st) (dAt : WAt newP (toLex (1,0)) 1) (u : Key) (c : ℂ) :
    WAt (phi (c • presentedPBWBasis ℂ 2 u)) (degree u) (val u c) := by
  simp only [pbw,map_smul,map_mul,map_pow,image_R,image_Q,image_P,image_Z,packed]
  simpa only [degree,one_pow,mul_one] using WAt.smul (WAt.mul (WAt.mul (WAt.mul (powerAt tAt (iT u))
    (powerAt S_at (iS u))) (powerAt R_at (iR u))) (powerAt dAt (iD u))) c

private theorem first_degree (u : Key) : (ofLex (degree u)).1 = (iD u : ℤ) := by
  change ((iT u • (0,3) + iS u • (0,2) + iR u • (0,0) + iD u • (1,0) : ℤ × ℤ)).1 = _
  simp

private def readAt (u : Key) (f : Polynomial (Polynomial (Polynomial ℂ))) : ℂ :=
  (((f.coeff (iT u)).coeff (iS u)).coeff (iR u))

private theorem pack_ne_zero (I : Finset Key) (u : Key) (hu : u ∈ I) (M : Degree)
    (c : Key → ℂ) (nz : c u ≠ 0) (same : ∀ i ∈ I, degree i=M) :
    ∑ i ∈ I, pack i (c i) ≠ 0 := by
  intro eq
  have test := congrArg (readAt u) eq
  have read (i : Key) (hi : i ∈ I) (hne : i ≠ u) : readAt u (pack i (c i)) = 0 := by
    have d : iD i=iD u := by
      exact_mod_cast (first_degree i).symm.trans
        ((congrArg (fun x : Degree => (ofLex x).1) ((same i hi).trans (same u hu).symm)).trans (first_degree u))
    by_cases j : iT i=iT u <;> by_cases k : iS i=iS u <;> by_cases l : iR i=iR u <;>
      simp [readAt,pack,Polynomial.coeff_monomial,j,k,l] <;>
      exfalso <;> apply hne <;> ext t <;> rcases t with t|t <;> fin_cases t <;> assumption
  change (((∑ i ∈ I, pack i (c i)).coeff (iT u)).coeff (iS u)).coeff (iR u) = _ at test
  simp only [Polynomial.finsetSum_coeff] at test
  change (∑ i ∈ I, readAt u (pack i (c i))) = readAt u 0 at test
  rw [Finset.sum_eq_single u read (by simp [hu])] at test
  exact nz (by simpa [readAt,pack] using test)

private theorem term_in_base (u : Key) (c : ℂ) : val u c ∈ BaseSymbolField := by
  have rc : rSymbol ∈ BaseSymbolField := BaseSymbolField.algebraMap_mem _
  have pc : P0 ∈ BaseSymbolField := BaseSymbolField.algebraMap_mem _
  have b : B0 ∈ BaseSymbolField := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
  have ts : st ∈ BaseSymbolField := BaseSymbolField.div_mem b (BaseSymbolField.mul_mem (by norm_num) rc)
  have zs : ss ∈ BaseSymbolField := BaseSymbolField.mul_mem (BaseSymbolField.pow_mem rc (-2 : ℤ)) pc
  rw [packed]
  exact BaseSymbolField.mul_mem (BaseSymbolField.algebraMap_mem _)
    (BaseSymbolField.mul_mem (BaseSymbolField.mul_mem (BaseSymbolField.toSubalgebra.pow_mem ts (iT u))
      (BaseSymbolField.toSubalgebra.pow_mem zs (iS u))) (BaseSymbolField.toSubalgebra.pow_mem rc (iR u)))

theorem image_symbol_of_components (tAt : WAt newQ (deg 3) st) (dAt : WAt newP (toLex (1,0)) 1) (w : W) : PhysicalFieldSymbol.lead (phi w) ∈ BaseSymbolField := by
  classical
  by_cases hw : w=0
  · simp [hw]
  let b := presentedPBWBasis ℂ 2
  let c := b.repr w
  let S := c.support
  have repr : ∑ u ∈ S, c u • b u = w := b.linearCombination_repr w
  have sn : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun e => hw (by simpa [e] using repr.symm)
  obtain ⟨u,hu,maximal⟩ := Finset.exists_max_image S degree sn
  let M := degree u
  let I := S.filter fun i => degree i=M
  have topi : u ∈ I := Finset.mem_filter.mpr ⟨hu,rfl⟩
  have same (i) (hi : i ∈ I) := (Finset.mem_filter.mp hi).2
  let v (i : Key) := if degree i=M then val i (c i) else 0
  have sumId : ∑ i ∈ S,v i = ∑ i ∈ I,val i (c i) := by simp [v,I,Finset.sum_filter]
  have nonzero : ∑ i ∈ S, v i ≠ 0 := by
    rw [sumId,←map_sum]
    intro h
    exact pack_ne_zero I u topi M c (Finsupp.mem_support_iff.mp hu) same
      (GradedLeading.outputPolynomial_injective (h.trans GradedLeading.outputPolynomial.map_zero.symm))
  have atM (i : Key) (hi : i ∈ S) : WAt (phi (c i • b i)) M (v i) := by
    by_cases eq : degree i=M
    · simpa [v,eq,b] using termAt tAt dAt i (c i)
    · simpa [v,eq,b] using (termAt tAt dAt i (c i)).weaken (lt_of_le_of_ne (maximal i hi) eq)
  have result := (sumAt S _ M v atM).lead nonzero
  rw [←map_sum,repr] at result
  rw [result,sumId]
  exact BaseSymbolField.sum_mem fun i _ => term_in_base i (c i)

#print axioms pbw
#print axioms pack_ne_zero
#print axioms image_symbol_of_components
end
end RankTwoAudit.ImageSymbol
