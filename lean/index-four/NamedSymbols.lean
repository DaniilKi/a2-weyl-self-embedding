import SymbolComponents

/-! Bounded homogeneous components for the named physical chart operators. -/
namespace RankTwoAudit.NamedSymbols
open RankTwo RankTwo.Fractions RankTwo.LaurentChart ChartStencil StencilProduct FieldEvaluation
noncomputable section
local instance : Field CoefficientField := RatFunc.instField ℂ
local instance : Field ParameterField := RatFunc.instField CoefficientField
local instance : Field SymbolField := RatFunc.instField ParameterField

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 24000 in
theorem T_at : WAt newQ (deg 3) (B0/(5184*R)) := by
  let t := PhysicalSymbol.slot (-1) 0 0 (1/5184)
  have eq : normal newQ = compose t (normal numeratorB) := by
    apply unique_coefficients
    rw [realize_normal,compose_correct,realize_normal]
    apply LinearMap.ext
    intro f
    funext i k
    rw [chart_T newQ OreTable.orderSixNumerator]
    simp [LaurentFibre.T,t,Module.End.mul_apply,PhysicalSymbol.slot_action,chart_B]
    ring
  change At _ _ _
  rw [eq]
  have bound := At.mul (shift_at (-1) (1/5184)) B_at
  have const : cplx (1/5184) = (1/5184:SymbolField) := by
    change cHom ((1:ℂ)/5184) = _
    rw [map_div₀,map_one,show cHom 5184=5184 from map_natCast _ 5184]
  have factors : cplx (1/5184)*R^(-1:ℤ)*B0 = B0/(5184*R) := by
    rw [const]
    simp only [zpow_neg_one,div_eq_mul_inv,mul_inv_rev,one_mul]
    ring
  exact ⟨bound.1,bound.2.trans factors⟩

abbrev transverse : Degree := toLex (1,0)
private theorem euler_index : At (StencilProduct.monomial (3,0) 1 0 5) transverse (5*R^4) := by
  let u : RawIndex := ((3,0),powers 1 0)
  have repr : unitTerm u 5 = StencilProduct.monomial (3,0) 1 0 5 := by simp [unitTerm,u,powers,Finsupp.single_apply]
  have wt0 : wt u=transverse := by norm_num [wt,u,powers,Finsupp.single_apply,weight,transverse]
  have ex0 : ex u=(4,0,0) := by norm_num [ex,u,powers,Finsupp.single_apply,symbolExp]
  rw [←repr]
  constructor
  · intro d hd
    rw [component_term,wt0,if_neg (ne_of_lt hd)]
  · rw [component_term,wt0,if_pos rfl,ex0,evaluate_single]
    change eta^(0:ℤ) * evalPair (AddMonoidAlgebra.single (0,4) 5) = _
    rw [evalPair_single]
    change eta^(0:ℤ) * (cplx 5 * R^(4:ℤ)*theta^(0:ℤ)) = _
    rw [show cplx 5 = 5 from cplx_nat 5]
    simp

theorem Euler_at : WAt EulerW transverse (5*R^4) := by
  let u := StencilProduct.monomial (3,0) 1 0 5 + PhysicalSymbol.slot 3 0 1 9 -
    PhysicalSymbol.slot 3 0 0 15
  have eq : normal EulerW=u := by
    apply unique_coefficients
    rw [realize_normal]
    apply LinearMap.ext
    intro f
    funext i k
    simp [u,chart_Euler,StencilProduct.monomial_apply,PhysicalSymbol.slot_action]
    ring
  change At _ _ _
  rw [eq]
  have low := (slot 3 0 1 9).weaken (j := transverse) (by decide)
  have lowest := (slot 3 0 0 15).weaken (j := transverse) (by decide)
  simpa [u] using (euler_index.add low).sub lowest

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 24000 in
theorem D_at : WAt newP transverse 1 := by
  let n := numeratorD newZ newQ
  have r3 : WAt (Rw*Rw*Rw) (deg 0) (R*R*R) := WAt.mul (WAt.mul R_at R_at) R_at
  have st := WAt.smul (WAt.mul (WAt.mul r3 S_at) T_at) 4
  have t := WAt.smul (WAt.mul R_at T_at) 144
  have last := WAt.smul r3 4
  have low := Z_at.weaken (j := transverse) (by decide)
  have lowST := st.weaken (j := transverse) (by decide)
  have lowT := t.weaken (j := transverse) (by decide)
  have lowR := last.weaken (j := transverse) (by decide)
  have high : WAt n transverse (5*R^4) := by
    dsimp only [n,numeratorD]
    simpa only [sub_zero,add_zero] using WAt.add (WAt.add (WAt.sub (WAt.sub Euler_at low) lowST) lowT) lowR
  let pre := PhysicalSymbol.slot (-4) 0 0 (1/5)
  have eq : normal newP = compose pre (normal n) := by
    apply unique_coefficients
    rw [realize_normal,compose_correct,realize_normal]
    apply LinearMap.ext
    intro f
    funext i k
    have num := congrArg (fun w : W => chart w f (i+4) k) OreTable.transverseNumerator
    simp only [map_smul,map_mul,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
      Module.End.mul_apply,chart_r,mon,LinearMap.coe_mk,AddHom.coe_mk,sub_zero] at num
    rw [show i+4-1-1-1-1=i by omega] at num
    simp [pre,n,Module.End.mul_apply,PhysicalSymbol.slot_action]
    linear_combination num/5
  change At _ _ _
  rw [eq]
  have result := At.mul (shift_at (-4) (1/5)) high
  have scale : cplx (1/5) = (1/5:SymbolField) := by
    change cHom ((1:ℂ)/5) = _
    rw [map_div₀,map_one,show cHom 5=5 from map_natCast _ 5]
  have rn : R ≠ 0 := by simp [R,FieldEvaluation.r,RatFunc.X_ne_zero]
  rw [scale] at result
  convert result using 1 <;> simp [show deg 0 = 0 from rfl] <;> field_simp

private theorem p_ne : P0 ≠ 0 := by simp [P0,FieldEvaluation.p,RatFunc.X_ne_zero]

private theorem b_ne : B0 ≠ 0 := by
  intro h
  have d := (RankTwo.QuarticSymbol.degree_and_pole FieldEvaluation.p RatFunc.X_ne_zero).2
  change B0.intDegree = 3 at d
  simp [h] at d

theorem chart_leads :
    PhysicalFieldSymbol.lead Yw = Y ∧ PhysicalFieldSymbol.lead Hw = H ∧
    PhysicalFieldSymbol.lead Kw = H ∧ PhysicalFieldSymbol.lead Zw = V0 ∧
    PhysicalFieldSymbol.lead numeratorA = P0 ∧ PhysicalFieldSymbol.lead numeratorB = B0 := by
  have hn : H ≠ 0 := mul_ne_zero (pow_ne_zero _ FieldEvaluation.eta_ne) FieldEvaluation.theta_ne
  have yn : Y ≠ 0 := mul_ne_zero (pow_ne_zero _ FieldEvaluation.eta_ne) FieldEvaluation.theta_ne
  exact ⟨Y_at.lead yn,H_at.lead hn,K_at.lead hn,PhysicalFieldSymbol.lead_z,A_at.lead p_ne,B_at.lead b_ne⟩

theorem output_leads :
    PhysicalFieldSymbol.lead Rw = R ∧ PhysicalFieldSymbol.lead newQ = B0/(5184*R) ∧
    PhysicalFieldSymbol.lead newP = 1 ∧ PhysicalFieldSymbol.lead newZ = R^(-2:ℤ)*P0 := by
  have rn : R ≠ 0 := by simp [R,FieldEvaluation.r,RatFunc.X_ne_zero]
  exact ⟨R_at.lead rn,T_at.lead (div_ne_zero b_ne (mul_ne_zero (by norm_num) rn)),
    D_at.lead one_ne_zero,S_at.lead (mul_ne_zero (zpow_ne_zero _ rn) p_ne)⟩

#print axioms chart_leads
#print axioms output_leads
#print axioms T_at
#print axioms D_at
end
end RankTwoAudit.NamedSymbols
