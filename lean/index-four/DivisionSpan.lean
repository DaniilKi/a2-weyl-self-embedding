import WeylPowerBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Finite spanning and Ore denominators for the actual Weyl fraction field.
The scalar action in the application is right multiplication by the image
of phiFraction. No finite-dimensionality of the ambient ring is assumed. -/
namespace RankTwoAudit.DivisionSpan
open Module

variable {J L : Type*} [DivisionRing J] [DivisionRing L] [Module J L]

def multipliers (V : Submodule J L) : Subring L where
  carrier := {a | ∀ x ∈ V, a*x ∈ V}
  one_mem' x hx := by simpa
  zero_mem' x _ := by simp
  add_mem' ha hb x hx := by simpa [add_mul] using V.add_mem (ha x hx) (hb x hx)
  neg_mem' ha x hx := by simpa using V.neg_mem (ha x hx)
  mul_mem' ha hb x hx := by simpa [mul_assoc] using ha _ (hb x hx)

/-- A finite right space stable under left multiplication by a is stable
under left multiplication by a⁻¹, even when the ambient ring is infinite
dimensional. scalar_mul records the side on which J acts. -/
theorem inverse_mem (V : Submodule J L) [Module.Finite J V]
    (scalar_mul : ∀ (a : L) (c : J) (x : L), a*(c • x) = c • (a*x))
    {a : L} (ha : a ∈ multipliers V) : a⁻¹ ∈ multipliers V := by
  by_cases h0 : a = 0
  · subst a
    simp
  let m : V →ₗ[J] V :=
    { toFun := fun x => ⟨a*x.val,ha _ x.property⟩
      map_add' := fun x y => Subtype.ext (mul_add ..)
      map_smul' := fun c x => Subtype.ext (scalar_mul a c x.val) }
  have inj : Function.Injective m := by
    intro x y eq
    exact Subtype.ext (mul_left_cancel₀ h0 (congrArg Subtype.val eq))
  intro x hx
  obtain ⟨y,hy⟩ := m.surjective_of_injective inj ⟨x,hx⟩
  have eq : a*y.val=x := congrArg Subtype.val hy
  simp [←eq,h0]

theorem multiplier_of_table {ι : Type*} (e : ι → L)
    (scalar_mul : ∀ (a : L) (c : J) (x : L), a*(c • x) = c • (a*x))
    (a : L) (rows : ∀ i, a*e i ∈ Submodule.span J (Set.range e)) :
    a ∈ multipliers (Submodule.span J (Set.range e)) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; exact rows i
  | zero => simp
  | add x y _ _ hx hy => simpa [mul_add] using Submodule.add_mem _ hx hy
  | smul c x _ ih => rw [scalar_mul]; exact Submodule.smul_mem _ c ih

def rightMultipliers (V : Submodule J L) : Subring L where
  carrier := {a | ∀ x ∈ V, x*a ∈ V}
  one_mem' x hx := by simpa
  zero_mem' x _ := by simp
  add_mem' ha hb x hx := by simpa [mul_add] using V.add_mem (ha x hx) (hb x hx)
  neg_mem' ha x hx := by simpa using V.neg_mem (ha x hx)
  mul_mem' ha hb x hx := by simpa [mul_assoc] using hb _ (ha x hx)

theorem inverse_right_mem (V : Submodule J L) [Module.Finite J V]
    (scalar_mul : ∀ (c : J) (x a : L), (c • x)*a = c • (x*a))
    {a : L} (ha : a ∈ rightMultipliers V) : a⁻¹ ∈ rightMultipliers V := by
  by_cases h0 : a = 0
  · subst a; simp
  let m : V →ₗ[J] V :=
    { toFun := fun x => ⟨x.val*a,ha _ x.property⟩
      map_add' := fun x y => Subtype.ext (add_mul ..)
      map_smul' := fun c x => Subtype.ext (scalar_mul c x.val a) }
  have inj : Function.Injective m := fun x y h => Subtype.ext (mul_right_cancel₀ h0 (congrArg Subtype.val h))
  intro x hx
  obtain ⟨y,hy⟩ := m.surjective_of_injective inj ⟨x,hx⟩
  have eq : y.val*a=x := congrArg Subtype.val hy
  simp [←eq,h0]

theorem right_multiplier_of_table {ι : Type*} (e : ι → L)
    (scalar_mul : ∀ (c : J) (x a : L), (c • x)*a = c • (x*a))
    (a : L) (rows : ∀ i, e i*a ∈ Submodule.span J (Set.range e)) :
    a ∈ rightMultipliers (Submodule.span J (Set.range e)) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x h => obtain ⟨i,rfl⟩ := h; exact rows i
  | zero => simp
  | add x y _ _ hx hy => simpa [add_mul] using Submodule.add_mem _ hx hy
  | smul c x _ ih => rw [scalar_mul]; exact Submodule.smul_mem _ c ih

end RankTwoAudit.DivisionSpan

namespace RankTwo.Fractions
open AlgebraicAnalysis AlgebraicAnalysis.Weyl MulOpposite OreLocalization nonZeroDivisors Module
open RankTwoAudit.DivisionSpan
noncomputable section

/-- Every element of the actual fraction ring has a right Weyl denominator. -/
theorem exists_weyl_right_fraction (t : F) :
    ∃ n s : W, ofWeyl s ≠ 0 ∧ t = ofWeyl n * (ofWeyl s)⁻¹ := by
  obtain ⟨q,rfl⟩ := op_surjective t
  induction q using OreLocalization.ind with
  | _ n s =>
    have hs : ofWeyl s.val.unop ≠ 0 := by
      intro hz
      exact (OreLocalization.numerator_isUnit s).ne_zero (congrArg unop hz)
    refine ⟨n.unop,s.val.unop,hs,?_⟩
    have h : op (n /ₒ s) * ofWeyl s.val.unop = ofWeyl n.unop := by
      apply unop_injective
      exact OreLocalization.mul_cancel
    rw [←h,mul_assoc,mul_inv_cancel₀ hs,mul_one]

theorem scalar_commutes_fraction (c : ℂ) (t : F) :
    Commute (ofWeyl (algebraMap ℂ W c)) t := by
  obtain ⟨n,s,_,rfl⟩ := exists_weyl_right_fraction t
  have h (v : W) : Commute (ofWeyl (algebraMap ℂ W c)) (ofWeyl v) :=
    (show Commute _ v from Algebra.commutes c v).map ofWeyl
  exact (h n).mul_right (h s).inv_right₀

/-- Clear one common *right* polynomial denominator for a finite set of
fractions. The new denominator multiplies the old one on the right. -/
theorem common_right_denominator (T : Finset F) :
    ∃ d : W, ofWeyl d ≠ 0 ∧ ∀ x ∈ T, ∃ n : W, x*ofWeyl d = ofWeyl n := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp⟩
  | @insert x T _ ih =>
    obtain ⟨d,hd,nums⟩ := ih
    obtain ⟨n,s,hs,he⟩ := exists_weyl_right_fraction (x*ofWeyl d)
    refine ⟨d*s,by simpa only [map_mul] using mul_ne_zero hd hs,?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact ⟨n,by rw [map_mul,←mul_assoc,he,mul_assoc,inv_mul_cancel₀ hs,mul_one]⟩
    · obtain ⟨m,hm⟩ := nums t ht
      exact ⟨m*s,by rw [map_mul,map_mul,←mul_assoc,hm]⟩

/-- An everywhere nonzero-on-nonzero multiplicative Weyl polynomial symbol
has a multiplicative extension to actual Ore fractions. -/
theorem exists_fraction_lead {E : Type*} [Field E] (lead : W →*₀ E)
    (regular : ∀ w : W, w ≠ 0 → lead w ≠ 0) :
    ∃ lift : F →*₀ E, ∀ w, lift (ofWeyl w) = lead w := by
  let f : Wᵐᵒᵖ →* E :=
    { toFun := fun w => lead w.unop
      map_one' := lead.map_one
      map_mul' := fun x y => (lead.map_mul y.unop x.unop).trans (mul_comm _ _) }
  let units : (Wᵐᵒᵖ)⁰ →* Eˣ := Units.liftRight
    (f.comp (nonZeroDivisors Wᵐᵒᵖ).subtype)
    (fun s => Units.mk0 (f s) (regular s.val.unop
      (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp s.property) (congrArg op h)))) (fun _ => rfl)
  let g := OreLocalization.universalMulHom f units (fun _ => rfl)
  have ext (w : W) : g (ofWeyl w).unop = lead w :=
    OreLocalization.universalMulHom_commutes f units _ (r := op w)
  let lift : F →*₀ E :=
    { toFun := fun z => g z.unop
      map_zero' := by simpa only [map_zero] using ext 0
      map_one' := g.map_one
      map_mul' := fun x y => (g.map_mul y.unop x.unop).trans (mul_comm _ _) }
  exact ⟨lift,ext⟩

theorem fraction_lead_ext {E : Type*} [Field E] {S T : F →*₀ E}
    (h : ∀ w, S (ofWeyl w) = T (ofWeyl w)) : S=T := by
  ext x
  obtain ⟨n,d,_,rfl⟩ := exists_weyl_right_fraction x
  simp only [map_mul,map_inv₀,h]

/-- The maximal-term sum law needs to be proved only on polynomial Weyl
operators. Clearing denominators transfers it to the full division ring. -/
theorem exists_fraction_symbol {E : Type*} [Field E] (lead : W →*₀ E)
    (regular : ∀ w : W, w ≠ 0 → lead w ≠ 0)
    (top : ∀ n : Fin 4 → W, (∃ i, n i ≠ 0) →
      ∃ I : Finset (Fin 4), I.Nonempty ∧ (∀ i ∈ I, n i ≠ 0) ∧
        ((∑ i ∈ I, lead (n i)) ≠ 0 → lead (∑ i, n i) = ∑ i ∈ I, lead (n i))) :
    ∃ S : PowerBasisTransfer.Symbol F E, ∀ w, S.lead (ofWeyl w) = lead w := by
  classical
  obtain ⟨lift,ext⟩ := exists_fraction_lead lead regular
  refine ⟨⟨lift,?_⟩,ext⟩
  intro x hx
  obtain ⟨d,hd,nums⟩ := common_right_denominator (Finset.univ.image x)
  have num (i : Fin 4) := nums (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))
  choose n hn using num
  have nz (i : Fin 4) : n i ≠ 0 ↔ x i ≠ 0 := by
    constructor
    · intro h he
      have eq : ofWeyl (n i) = 0 := by rw [←hn,he,zero_mul]
      have := Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
      exact h (ofWeyl.injective (eq.trans ofWeyl.map_zero.symm))
    · intro h he
      exact mul_ne_zero h hd (by rw [hn,he,map_zero])
  obtain ⟨j,hj⟩ := hx
  obtain ⟨I,him,hm,ht⟩ := top n ⟨j,(nz j).2 hj⟩
  refine ⟨I,him,fun i hi => (nz i).1 (hm i hi),?_⟩
  intro h
  have coeff (i : Fin 4) : lead (n i) = lift (x i)*lift (ofWeyl d) := by
    rw [←ext,←hn,map_mul]
  have ds : lift (ofWeyl d) ≠ 0 := (map_ne_zero lift).2 hd
  have subsum : (∑ i ∈ I, lead (n i)) = (∑ i ∈ I, lift (x i))*lift (ofWeyl d) := by
    simp only [coeff,Finset.sum_mul]
  have sum_num : ofWeyl (∑ i, n i) = (∑ i, x i)*ofWeyl d := by
    simp only [map_sum,←hn,Finset.sum_mul]
  have hh := ht (by rw [subsum]; exact mul_ne_zero h ds)
  rw [subsum,←ext,sum_num,map_mul] at hh
  exact mul_right_cancel₀ ds hh

theorem image_symbol_of_polynomials {E K : Type*} [Field E] [Field K] [Algebra K E]
    (B : IntermediateField K E) (S : PowerBasisTransfer.Symbol F E)
    (poly : ∀ w : W, S.lead (ofWeyl (phi w)) ∈ B) (t : F) : S.lead (phiFraction t) ∈ B := by
  obtain ⟨n,d,_,rfl⟩ := exists_weyl_right_fraction t
  simpa only [map_mul,map_inv₀,phiFraction_extends] using B.mul_mem (poly n) (B.inv_mem (poly d))

/-- For the actual Weyl fraction ring, an inverse-closed subring containing
the constants and the four physical generators contains every fraction. -/
theorem fraction_subring_eq_top (U : Subring F)
    (invU : ∀ a ∈ U, a⁻¹ ∈ U)
    (constants : ∀ c : ℂ, ofWeyl (algebraMap ℂ W c) ∈ U)
    (generators : ∀ i, ofWeyl (gen i) ∈ U) : U = ⊤ := by
  have polynomials (w : W) : ofWeyl w ∈ U := by
    let proj := RingQuot.mkAlgHom ℂ (freeWeylRelation (Matrix.J (Fin 2) ℂ))
    obtain ⟨q,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (freeWeylRelation (Matrix.J (Fin 2) ℂ)) w
    change ofWeyl (proj q) ∈ U
    induction q using FreeAlgebra.induction ℂ (Fin 2 ⊕ Fin 2) with
    | grade0 c => rw [proj.commutes]; exact constants c
    | grade1 i => exact generators i
    | mul u v hu hv => simpa only [map_mul] using U.mul_mem hu hv
    | add u v hu hv => simpa only [map_add] using U.add_mem hu hv
  apply top_unique
  intro t _
  obtain ⟨n,s,_,rfl⟩ := exists_weyl_right_fraction t
  exact U.mul_mem (polynomials n) (invU _ (polynomials s))

section RightSpan
local instance : Module Fᵐᵒᵖ F := Module.compHom F phiFraction.op

private theorem left_coeff (a : F) (c : Fᵐᵒᵖ) (x : F) :
    a*(c • x) = c • (a*x) := (mul_assoc a x (phiFraction c.unop)).symm

/-- A four-by-n table over the actual image, plus 1 in the proposed span,
is sufficient for spanning the *entire* right fraction ring. -/
theorem span_eq_top_of_generator_table {ι : Type*} [Finite ι] (e : ι → F)
    (h1 : 1 ∈ Submodule.span Fᵐᵒᵖ (Set.range e))
    (table : ∀ i j, ofWeyl (gen i)*e j ∈ Submodule.span Fᵐᵒᵖ (Set.range e)) :
    Submodule.span Fᵐᵒᵖ (Set.range e) = ⊤ := by
  let V := Submodule.span Fᵐᵒᵖ (Set.range e)
  let : Module.Finite Fᵐᵒᵖ V := Module.Finite.span_of_finite _ (Set.finite_range e)
  have constants (c : ℂ) : ofWeyl (algebraMap ℂ W c) ∈ multipliers V := by
    intro x hx
    rw [(scalar_commutes_fraction c x).eq]
    have h := V.smul_mem (op (ofWeyl (algebraMap ℂ W c))) hx
    change x * phiFraction (ofWeyl (algebraMap ℂ W c)) ∈ V at h
    simpa only [phiFraction_extends,phi.commutes] using h
  have all := fraction_subring_eq_top (multipliers V)
    (fun _ ha => inverse_mem V left_coeff ha) constants
    (fun i => multiplier_of_table e left_coeff _ (table i))
  apply top_unique
  intro x _
  have hx : x ∈ multipliers V := all ▸ Subring.mem_top x
  simpa using hx 1 h1

theorem right_index_le_four_of_table (e : Fin 4 → F)
    (h1 : 1 ∈ Submodule.span Fᵐᵒᵖ (Set.range e))
    (h : ∀ i j, ofWeyl (gen i)*e j ∈ Submodule.span Fᵐᵒᵖ (Set.range e)) :
    finrank Fᵐᵒᵖ F ≤ 4 := by
  simpa using finrank_le_of_span_eq_top (span_eq_top_of_generator_table e h1 h)

/-- The spanning witnesses need not be the independent powers of Z. -/
noncomputable def rightPowerBasisOfTable (e : Fin 4 → F)
    (h1 : 1 ∈ Submodule.span Fᵐᵒᵖ (Set.range e))
    (h : ∀ i j, ofWeyl (gen i)*e j ∈ Submodule.span Fᵐᵒᵖ (Set.range e))
    (indep : LinearIndependent Fᵐᵒᵖ (fun i : Fin 4 => fibreZ ^ (i : ℕ))) : RightBasis := by
  have hs := span_eq_top_of_generator_table e h1 h
  letI : Module.Finite Fᵐᵒᵖ F := Module.Finite.of_fg_top (hs ▸ Submodule.fg_span (Set.finite_range e))
  apply basisOfLinearIndependentOfCardEqFinrank indep
  exact le_antisymm indep.fintype_card_le_finrank (by simpa using right_index_le_four_of_table e h1 h)

@[simp] theorem rightPowerBasisOfTable_apply (e h1 h indep) (i : Fin 4) :
    rightPowerBasisOfTable e h1 h indep i = fibreZ^(i : ℕ) := by
  simp [rightPowerBasisOfTable]

end RightSpan

section LeftSpan

/-- All left scalars in the statement and proof are through phiFraction. -/
theorem left_span_eq_top_of_generator_table {ι : Type*} [Finite ι] (e : ι → F) :
    letI := Module.compHom F phiFraction
    1 ∈ Submodule.span F (Set.range e) →
    (∀ i j, e j*ofWeyl (gen i) ∈ Submodule.span F (Set.range e)) →
    Submodule.span F (Set.range e) = ⊤ := by
  let := Module.compHom F phiFraction
  intro h1 table
  let V := Submodule.span F (Set.range e)
  let : Module.Finite F V := Module.Finite.span_of_finite _ (Set.finite_range e)
  have constants (c : ℂ) : ofWeyl (algebraMap ℂ W c) ∈ rightMultipliers V := by
    intro x hx
    rw [← (scalar_commutes_fraction c x).eq]
    have h := V.smul_mem (ofWeyl (algebraMap ℂ W c)) hx
    change phiFraction (ofWeyl (algebraMap ℂ W c)) * x ∈ V at h
    simpa only [phiFraction_extends,phi.commutes] using h
  have all := fraction_subring_eq_top (rightMultipliers V)
    (fun _ ha => inverse_right_mem V (fun c x a => mul_assoc (phiFraction c) x a) ha) constants
    (fun i => right_multiplier_of_table (J := F) e (fun c x a => mul_assoc (phiFraction c) x a) _ (table i))
  apply top_unique
  intro x _
  have hx : x ∈ rightMultipliers V := all ▸ Subring.mem_top x
  simpa using hx 1 h1

theorem left_index_eq_four_of_table (e : Fin 4 → F) :
    letI := Module.compHom F phiFraction
    1 ∈ Submodule.span F (Set.range e) →
    (∀ i j, e j*ofWeyl (gen i) ∈ Submodule.span F (Set.range e)) →
    LinearIndependent F (fun i : Fin 4 => fibreZ ^ (i : ℕ)) → imageLeftDimension = 4 := by
  let := Module.compHom F phiFraction
  intro h1 h indep
  have hs := left_span_eq_top_of_generator_table e h1 h
  let : Module.Finite F F := Module.Finite.of_fg_top (hs ▸ Submodule.fg_span (Set.finite_range e))
  change finrank F F = 4
  exact le_antisymm (by simpa using finrank_le_of_span_eq_top hs) (by simpa using indep.fintype_card_le_finrank)

end LeftSpan

local instance : Field CoefficientField := RatFunc.instField ℂ
local instance : Field ParameterField := RatFunc.instField CoefficientField
local instance : Field SymbolField := RatFunc.instField ParameterField

section Assemble
open PowerBasisTransfer

/-- Independence of four symbols lifts using the maximal-term sum property.
This version only needs the image symbols to lie in an intermediate field. -/
private theorem independent_of_leads {R E k : Type*} [DivisionRing R] [Field E] [Field k]
    [Algebra k E] [Module R F] (s : Symbol F E)
    (coeff : R →*₀ k) (action : ∀ c x, s.lead (c • x) = coeff c • s.lead x)
    (v : Fin 4 → F) (hi : LinearIndependent k (fun i => s.lead (v i))) :
    LinearIndependent R v := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c he j
  by_contra hj
  have hv : v j ≠ 0 := fun h => hi.ne_zero j (by simp [h])
  obtain ⟨I,hn,hm,ht⟩ := s.topSum (fun i => c i • v i) ⟨j,smul_ne_zero hj hv⟩
  let d (i : Fin 4) : k := if i ∈ I then coeff (c i) else 0
  have eq : (∑ i, d i • s.lead (v i)) = ∑ i ∈ I, s.lead (c i • v i) := by
    simp [d,action,ite_smul,Finset.sum_ite_mem]
  obtain ⟨i,him⟩ := hn
  have hc : c i ≠ 0 := fun h => hm i him (by simp [h])
  have hd : d i ≠ 0 := by simpa [d,him] using (map_ne_zero coeff).2 hc
  have hsum : (∑ i ∈ I, s.lead (c i • v i)) ≠ 0 := by
    intro h
    exact hd (Fintype.linearIndependent_iff.mp hi d (eq.trans h) i)
  have contra := ht hsum
  rw [he,map_zero] at contra
  exact hsum contra.symm

private theorem powers_in_symbol_field :
    LinearIndependent BaseSymbolField (fun i : Fin 4 =>
      (RatFunc.X : SymbolField) ^ (i : ℕ)) := by
  have hd := (QuarticSymbol.degree_and_pole (RatFunc.X : ParameterField) RatFunc.X_ne_zero).1
  change finrank BaseSymbolField SymbolField = 4 at hd
  let : Module.Finite BaseSymbolField SymbolField := Module.finite_of_finrank_pos (by omega)
  apply primitiveQuartic hd (QuarticSymbol.noIntermediate (RatFunc.X : ParameterField) RatFunc.X_ne_zero)
  rintro ⟨a,ha⟩
  have hx : (RatFunc.X : SymbolField) ∈ BaseSymbolField := ha ▸ a.property
  have top : BaseSymbolField = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X (K := ParameterField)]
    exact IntermediateField.adjoin_simple_le_iff.mpr hx
  have hone := IntermediateField.finrank_eq_one_iff_eq_top.mpr top
  omega

/-- An explicit replacement for the basis and dimension fields of
WeylSymbolData. The two finite families used for spanning may differ. -/
noncomputable def weylSymbolDataOfTables (s : Symbol F SymbolField)
    (scalar : ∀ j, s.lead (phiFraction j) ∈ BaseSymbolField)
    (z : s.lead fibreZ = RatFunc.X)
    (right left : Fin 4 → F) :
    letI := Module.compHom F phiFraction
    letI := Module.compHom F phiFraction.op
    1 ∈ Submodule.span Fᵐᵒᵖ (Set.range right) →
    1 ∈ Submodule.span F (Set.range left) →
    (∀ i j, ofWeyl (gen i)*right j ∈ Submodule.span Fᵐᵒᵖ (Set.range right)) →
    (∀ i j, left j*ofWeyl (gen i) ∈ Submodule.span F (Set.range left)) →
    WeylSymbolData := by
  let := Module.compHom F phiFraction
  let := Module.compHom F phiFraction.op
  intro rightOne leftOne rightRows leftRows
  let coeff : F →*₀ BaseSymbolField :=
    { toFun := fun j => ⟨_,scalar j⟩
      map_one' := Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp) }
  let coeffR : Fᵐᵒᵖ →*₀ BaseSymbolField :=
    { toFun := fun j => coeff j.unop
      map_one' := coeff.map_one
      map_zero' := coeff.map_zero
      map_mul' := fun x y => (coeff.map_mul y.unop x.unop).trans (mul_comm _ _) }
  let v (i : Fin 4) := fibreZ ^ (i : ℕ)
  have hi : LinearIndependent BaseSymbolField (fun i => s.lead (v i)) := by
    simpa only [v,map_pow,z] using powers_in_symbol_field
  have hl := independent_of_leads s coeff
    (fun j x => s.lead.map_mul (phiFraction j) x) v hi
  have hr := independent_of_leads s coeffR
    (fun j x => (s.lead.map_mul x (phiFraction j.unop)).trans (mul_comm _ _)) v hi
  exact ⟨s,scalar,z,rightPowerBasisOfTable right rightOne rightRows hr,
    rightPowerBasisOfTable_apply _ _ _ _,left_index_eq_four_of_table left leftOne leftRows hl⟩

end Assemble

/-- The infinite symbolic conditions are confined to the polynomial Weyl
algebra. A single polynomial numerator/denominator identity identifies the
symbol of the named rational formula fibreZ. -/
theorem nonempty_symbol_data_of_polynomial_tests
    (lead : W →*₀ SymbolField) (regular : ∀ w : W, w ≠ 0 → lead w ≠ 0)
    (top : ∀ n : Fin 4 → W, (∃ i, n i ≠ 0) →
      ∃ I : Finset (Fin 4), I.Nonempty ∧ (∀ i ∈ I, n i ≠ 0) ∧
        ((∑ i ∈ I, lead (n i)) ≠ 0 → lead (∑ i, n i) = ∑ i ∈ I, lead (n i)))
    (scalar : ∀ w : W, lead (phi w) ∈ BaseSymbolField)
    (n d : W) (hd : ofWeyl d ≠ 0) (eq : fibreZ*ofWeyl d=ofWeyl n)
    (fraction : lead n=RatFunc.X*lead d) (right left : Fin 4 → F) :
    letI := Module.compHom F phiFraction
    letI := Module.compHom F phiFraction.op
    1 ∈ Submodule.span Fᵐᵒᵖ (Set.range right) →
    1 ∈ Submodule.span F (Set.range left) →
    (∀ i j, ofWeyl (gen i)*right j ∈ Submodule.span Fᵐᵒᵖ (Set.range right)) →
    (∀ i j, left j*ofWeyl (gen i) ∈ Submodule.span F (Set.range left)) →
    Nonempty WeylSymbolData := by
  let := Module.compHom F phiFraction
  let := Module.compHom F phiFraction.op
  intro r1 l1 rt lt
  obtain ⟨S,ext⟩ := exists_fraction_symbol lead regular top
  have image := image_symbol_of_polynomials BaseSymbolField S (fun w => by rw [ext]; exact scalar w)
  have z : S.lead fibreZ=RatFunc.X := by
    apply mul_right_cancel₀ ((map_ne_zero S.lead).2 hd)
    rw [←map_mul,eq,ext,ext,fraction]
  exact ⟨weylSymbolDataOfTables S image z right left r1 l1 rt lt⟩

/-- The concrete no-intermediate-*subring* conclusion for the named fraction
endomorphism, with exactly the published geometric input record. -/
theorem no_intermediate_subring_of_symbol_data (data : WeylSymbolData) (U : Subring F)
    (inc : phiFraction.range ≤ U) : U = phiFraction.range ∨ U = ⊤ := by
  classical
  by_cases le : U ≤ phiFraction.range
  · exact Or.inl (le_antisymm le inc)
  right
  obtain ⟨u,hu,ho⟩ := Set.not_subset.mp le
  let := Module.compHom F phiFraction
  let := Module.compHom F phiFraction.op
  let h := u-phiFraction (data.rightBasis.repr u 0).unop
  have hh : h ∈ U := U.sub_mem hu (inc (phiFraction.mem_range_self _))
  obtain ⟨br,_,hb,_⟩ := weylTranslatedPowerBases data u ho
  apply PowerBasisTransfer.subring_eq_top_of_powerBasis U h hh (R := Fᵐᵒᵖ) _ br hb
  intro c x hx
  exact U.mul_mem hx (inc (phiFraction.mem_range_self c.unop))

#print axioms exists_weyl_right_fraction
#print axioms right_index_le_four_of_table
#print axioms left_index_eq_four_of_table
#print axioms weylSymbolDataOfTables
#print axioms no_intermediate_subring_of_symbol_data
#print axioms exists_fraction_symbol
#print axioms nonempty_symbol_data_of_polynomial_tests
end
end RankTwo.Fractions
