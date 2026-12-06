import PhysicalFieldSymbol

/-! Bounded homogeneous components for the named physical chart operators. -/
namespace RankTwoAudit.NamedSymbols
open RankTwo RankTwo.Fractions RankTwo.LaurentChart ChartStencil StencilProduct FieldEvaluation
noncomputable section
local instance : Field CoefficientField := RatFunc.instField ℂ
local instance : Field ParameterField := RatFunc.instField CoefficientField
local instance : Field SymbolField := RatFunc.instField ParameterField

def At (w : Stencil) (g : Degree) (s : SymbolField) : Prop :=
  (∀ e, g < e → component e w=0) ∧ evaluate (component g w)=s

theorem At.bound {w g s} (h : At w g s) : ∀ u ∈ (flatten w).support, wt u ≤ g := by
  intro u hu
  by_contra! hg
  have zero := congrArg (fun q : Laurent => q.coeff (ex u)) (h.1 _ hg)
  change Finsupp.mapDomain gradeKey (flatten w) (gradeKey u) = 0 at zero
  rw [Finsupp.mapDomain_apply_of_injective gradeKey_injective] at zero
  exact Finsupp.mem_support_iff.mp hu zero

theorem At.weaken {w g s} (h : At w g s) {j : Degree} (hj : g<j) : At w j 0 :=
  ⟨fun e le => h.1 e (hj.trans le),by rw [h.1 j hj,map_zero]⟩

theorem At.add {w v g s t} (h : At w g s) (k : At v g t) : At (w+v) g (s+t) :=
  ⟨fun e le => by rw [map_add,h.1 e le,k.1 e le,zero_add],by rw [map_add,map_add,h.2,k.2]⟩

theorem At.sub {w v g s t} (h : At w g s) (k : At v g t) : At (w-v) g (s-t) :=
  ⟨fun e le => by rw [map_sub,h.1 e le,k.1 e le,sub_zero],by rw [map_sub,map_sub,h.2,k.2]⟩

theorem At.mul {w v g j s t} (h : At w g s) (k : At v j t) :
    At (compose w v) (g+j) (s*t) :=
  ⟨fun e hi => component_above_sum _ _ _ _ e h.bound k.bound hi,
   by rw [component_at_sum _ _ _ _ h.bound k.bound,map_mul,h.2,k.2]⟩

theorem At.lead {w : W} {g s} (h : At (normal w) g s) (hn : s ≠ 0) :
    PhysicalFieldSymbol.lead w = s := by
  have rw0 := PhysicalFieldSymbol.lead_eq_highest w
  have ev := h.2
  rw [←PhysicalFieldSymbol.layer_value] at ev
  rw [rw0,←ev]
  apply GradedLeading.highest_at (ev ▸ hn)
  intro e ne
  by_contra! hi
  apply ne
  exact (PhysicalFieldSymbol.layer_zero w e).mpr (h.1 e hi)

abbrev R := (RatFunc.C (RatFunc.C FieldEvaluation.r) : SymbolField)
abbrev H := FieldEvaluation.eta^2 * FieldEvaluation.theta
abbrev Y := FieldEvaluation.eta^3 * FieldEvaluation.theta
abbrev V0 := (RatFunc.X : SymbolField)
abbrev P0 := (RatFunc.C FieldEvaluation.p : SymbolField)
abbrev B0 := RankTwo.QuarticSymbol.value FieldEvaluation.p
abbrev cplx (c : ℂ) : SymbolField := RatFunc.C (RatFunc.C (RatFunc.C c))

theorem slot (a b : ℤ) (n : ℕ) (c : ℂ) : At (PhysicalSymbol.slot a b n c)
    (toLex (0,3*b+5*n)) (eta^(3*b+5*n) * (cplx c * R^(a-3*n) * theta^(b+2*n))) := by
  let top : Degree := toLex (0,3*b+5*n)
  have eq (g : Degree) : component g (PhysicalSymbol.slot a b n c) =
      if top=g then AddMonoidAlgebra.single (a-3*n,b+n,(n:ℤ)) c else 0 := by
    change AddMonoidAlgebra.ofCoeff (PhysicalSymbol.collect (PhysicalSymbol.slot a b n c) g) = _
    rw [PhysicalSymbol.slot_collect]
    by_cases h : top=g
    · subst g; simp [Finsupp.single_apply,top]
    · have ne : toLex (0,3*b+5*(n:ℤ)) ≠ g := h
      simp [top,Finsupp.single_apply,ne]
  constructor
  · intro e he
    rw [eq,if_neg (ne_of_lt he)]
  · rw [eq,if_pos rfl,evaluate_single]
    change eta^(3*(b+n)+2*n) * evalPair (AddMonoidAlgebra.single (b+n+n,a-3*n) c) = _
    rw [evalPair_single]
    ring_nf

abbrev WAt (w : W) := At (normal w)
abbrev deg (n : ℤ) : Degree := toLex (0,n)

theorem WAt.add {w v g s t} (h : WAt w g s) (k : WAt v g t) : WAt (w+v) g (s+t) := by
  change At (normalAdd (w+v)) _ _
  rw [map_add]
  exact At.add h k
theorem WAt.sub {w v g s t} (h : WAt w g s) (k : WAt v g t) : WAt (w-v) g (s-t) := by
  change At (normalAdd (w-v)) _ _
  rw [map_sub]
  exact At.sub h k
theorem WAt.mul {w v g j s t} (h : WAt w g s) (k : WAt v j t) : WAt (w*v) (g+j) (s*t) := by
  change At (normal (w*v)) _ _
  rw [normal_product]
  exact At.mul h k

theorem constant (c : ℂ) : WAt (algebraMap ℂ W c) (deg 0) (cplx c) := by
  have eq : normal (algebraMap ℂ W c) = PhysicalSymbol.slot 0 0 0 c := by
    apply unique_coefficients
    rw [realize_normal,chart.commutes,Algebra.algebraMap_eq_smul_one]
    apply LinearMap.ext
    intro f
    funext i k
    simp [PhysicalSymbol.slot_action]
  change At _ _ _
  rw [eq]
  simpa [deg] using slot 0 0 0 c

theorem WAt.smul {w g s} (h : WAt w g s) (c : ℂ) : WAt (c • w) g (cplx c * s) := by
  rw [Algebra.smul_def]
  simpa [show deg 0 = 0 from rfl] using WAt.mul (constant c) h

private theorem mon_slot (a b : ℤ) : realize (PhysicalSymbol.slot a b 0 1) = mon a b := by
  apply LinearMap.ext
  intro f
  funext i k
  simp [PhysicalSymbol.slot_action,mon]

theorem R_at : WAt Rw (deg 0) R := by
  have eq : normal Rw = PhysicalSymbol.slot 1 0 0 1 :=
    unique_coefficients ((realize_normal _).trans (chart_r.trans (mon_slot _ _).symm))
  change At _ _ _
  rw [eq]
  simpa [deg,cplx] using slot 1 0 0 1

theorem Y_at : WAt Yw (deg 3) Y := by
  have eq : normal Yw = PhysicalSymbol.slot 0 1 0 1 :=
    unique_coefficients ((realize_normal _).trans (chart_y.trans (mon_slot _ _).symm))
  change At _ _ _
  rw [eq]
  simpa [deg,cplx,Y] using slot 0 1 0 1

private theorem h_stencil (b : ℂ) :
    At (PhysicalSymbol.slot 3 (-1) 1 1 + PhysicalSymbol.slot 3 (-1) 0 b) (deg 2) H := by
  have main : At (PhysicalSymbol.slot 3 (-1) 1 1) (deg 2) H := by
    convert slot 3 (-1) 1 1 using 1 <;> norm_num [H,deg,cplx]
  have lower := (slot 3 (-1) 0 b).weaken (j := deg 2) (by decide)
  simpa using main.add lower

theorem H_at : WAt Hw (deg 2) H := by
  have eq : normal Hw = PhysicalSymbol.slot 3 (-1) 1 1 + PhysicalSymbol.slot 3 (-1) 0 (1/2) := by
    apply unique_coefficients
    rw [realize_normal,map_add]
    apply LinearMap.ext
    intro f
    funext i k
    simp [chart_H,LaurentFibre.H,PhysicalSymbol.slot_action]
    ring
  change At _ _ _
  rw [eq]
  exact h_stencil _

theorem K_at : WAt Kw (deg 2) H := by
  have eq : normal Kw = PhysicalSymbol.slot 3 (-1) 1 1 + PhysicalSymbol.slot 3 (-1) 0 1 := by
    apply unique_coefficients
    rw [realize_normal,map_add]
    apply LinearMap.ext
    intro f
    funext i k
    simp [chart_K,LaurentFibre.K,PhysicalSymbol.slot_action]
    ring
  change At _ _ _
  rw [eq]
  exact h_stencil _

theorem Z_at : WAt Zw (deg 1) V0 := by
  change At _ _ _
  rw [PhysicalSymbol.z_normal,PhysicalSymbol.zStencil]
  have main : At (PhysicalSymbol.slot 6 (-3) 2 1) (deg 1) V0 := by
    convert slot 6 (-3) 2 1 using 1 <;> norm_num [deg,cplx,eta,V0,theta_ne]
    exact (div_mul_cancel₀ _ theta_ne).symm
  have lo := (slot 6 (-3) 1 4).weaken (j := deg 1) (by decide)
  have low := (slot 6 (-3) 0 (15/4)).weaken (j := deg 1) (by decide)
  have lowest := (slot 0 (-1) 0 1).weaken (j := deg 1) (by decide)
  simpa using ((main.add lo).add low).sub lowest

theorem cplx_nat (n : ℕ) : cplx n = n := by simp [cplx]

theorem A_at : WAt numeratorA (deg 2) P0 := by
  have x : WAt (Zw*Zw) (deg 2) (V0*V0) := WAt.mul Z_at Z_at
  have y := WAt.smul K_at 24
  have eq : V0*V0 + cplx 24*H = P0 := by
    rw [show cplx 24 = 24 from cplx_nat 24,show H=(P0-V0^2)/24 from coord_h]
    ring
  exact eq ▸ WAt.add x y

theorem B_at : WAt numeratorB (deg 3) B0 := by
  have x : WAt (Zw*numeratorA) (deg 3) (V0*P0) := WAt.mul Z_at A_at
  have h : WAt (Hw*Zw) (deg 3) (H*V0) := WAt.mul H_at Z_at
  have full := WAt.add (WAt.add x (WAt.smul h 12)) (WAt.smul Y_at 216)
  have eq : V0*P0 + cplx 12*(H*V0) + cplx 216*Y = B0 := by
    rw [show cplx 12 = 12 from cplx_nat 12,show cplx 216 = 216 from cplx_nat 216,
      show Y=H^2/V0 from coord_y,show H=(P0-V0^2)/24 from coord_h]
    have facts := GradedLeading.named_components FieldEvaluation.p
    dsimp only at facts
    linear_combination facts.2.2
  exact eq ▸ full

theorem shift_at (a : ℤ) (c : ℂ) :
    At (PhysicalSymbol.slot a 0 0 c) (deg 0) (cplx c * R^a) := by
  simpa [deg] using slot a 0 0 c

def cHom : ℂ →+* SymbolField := (RatFunc.C : ParameterField →+* SymbolField).comp ((RatFunc.C : CoefficientField →+* ParameterField).comp (RatFunc.C : ℂ →+* CoefficientField))

theorem S_at : WAt newZ (deg 2) (R^(-2:ℤ)*P0) := by
  let t := PhysicalSymbol.slot (-2) 0 0 1
  have eq : normal newZ = compose t (normal (numeratorA-(24:ℂ) • 1)) := by
    apply unique_coefficients
    rw [realize_normal,compose_correct,realize_normal]
    apply LinearMap.ext
    intro f
    funext i k
    rw [chart_S newZ OreTable.orderFourNumerator]
    simp only [LaurentFibre.S,t,Module.End.mul_apply,PhysicalSymbol.slot_action,map_sub,map_smul,map_one,
      LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,chart_A]
    simp
  have hc : WAt ((24:ℂ) • (1:W)) (deg 0) (cplx 24) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using constant 24
  have low := hc.weaken (j := deg 2) (by decide)
  have st : WAt (numeratorA-(24:ℂ) • 1) (deg 2) P0 := by simpa using WAt.sub A_at low
  have bound := At.mul (shift_at (-2) 1) st
  change At _ _ _
  rw [eq]
  simpa [t,cplx,show deg 0 = 0 from rfl] using bound

#print axioms At.mul
#print axioms At.lead
#print axioms slot
#print axioms R_at
#print axioms Y_at
#print axioms H_at
#print axioms K_at
#print axioms Z_at
#print axioms A_at
#print axioms B_at
#print axioms S_at
end
end RankTwoAudit.NamedSymbols
