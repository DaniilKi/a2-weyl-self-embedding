import TableCriterion

/-! The two image scalar actions have different multiplier rings. The
right frame is 1,Z,H,HZ; its left counterpart is 1,Z,H',ZH'. -/
namespace RankTwoAudit.UpperBounds
open RankTwo RankTwo.Fractions RankTwo.LaurentChart MulOpposite
open DivisionSpan GeneratorRecovery TransverseRows
noncomputable section

private theorem r_family_right (i : Fin 4) : Rw*rightFamily i=rightFamily i*Rw := by
  fin_cases i
  · change Rw*1=1*Rw; simp
  · exact r_Z
  · exact r_H
  · exact ((show Commute Rw Hw from r_H).mul_right (show Commute Rw Zw from r_Z)).eq

private theorem r_family_left (i : Fin 4) : Rw*leftFamily i=leftFamily i*Rw := by
  fin_cases i
  · change Rw*1=1*Rw; simp
  · exact r_Z
  · exact r_Hp
  · exact ((show Commute Rw Zw from r_Z).mul_right (show Commute Rw Hp from r_Hp)).eq

theorem right_upper :
    letI := Module.compHom F phiFraction.op
    Submodule.span Fᵐᵒᵖ (Set.range (fun i => ofWeyl (rightFamily i))) = ⊤ := by
  let := Module.compHom F phiFraction.op
  let e : Fin 4 → F := fun i => ofWeyl (rightFamily i)
  let V := Submodule.span Fᵐᵒᵖ (Set.range e)
  let M := multipliers V
  let : Module.Finite Fᵐᵒᵖ V := Module.Finite.span_of_finite _ (Set.finite_range e)
  have acts (a : F) (c : Fᵐᵒᵖ) (x : F) : a*(c • x) = c • (a*x) := (mul_assoc a x (phiFraction c.unop)).symm
  have frame (i : Fin 4) : e i ∈ V := Submodule.subset_span ⟨i,rfl⟩
  have oneW : ofWeyl (1 : W) ∈ V := frame 0
  have oneF : (1:F) ∈ V := by simpa using oneW
  have constants (c : ℂ) : ofWeyl (algebraMap ℂ W c) ∈ M := by
    intro x hx
    rw [(scalar_commutes_fraction c x).eq]
    have h := V.smul_mem (op (ofWeyl (algebraMap ℂ W c))) hx
    change x * phiFraction (ofWeyl (algebraMap ℂ W c)) ∈ V at h
    simpa only [phiFraction_extends,phi.commutes] using h
  let B := pre M constants
  let P := LongitudinalSpan.rightPreimage V
  have divB {a b : W} (ne : a ≠ 0) (ha : a ∈ B) (hab : a*b ∈ B) : b ∈ B := by
    let _ := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
    exact cancel M constants (fun _ h => inverse_mem V acts h)
      (fun hz => ne (ofWeyl.injective (hz.trans ofWeyl.map_zero.symm))) ha hab
  have inside (w : W) (hw : w ∈ B) : w ∈ P := by
    change ofWeyl w ∈ M at hw
    change ofWeyl w ∈ V
    simpa using hw 1 oneF
  have table (w : W) (cols : ∀ i, w*rightFamily i ∈ P) : w ∈ B := by
    change ofWeyl w ∈ M
    apply multiplier_of_table e acts (ofWeyl w)
    intro i
    have col := cols i
    change ofWeyl (w*rightFamily i) ∈ V at col
    rw [map_mul] at col
    exact col
  have im (w : W) (hw : w ∈ P) (j : W) (hj : j ∈ phi.range) : w*j ∈ P :=
    LongitudinalSpan.rmul V hw hj
  have rmem : Rw ∈ B := by
    apply table
    intro i
    have comm := r_family_right i
    rw [comm]
    exact im _ (frame i) _ LongitudinalSpan.image_coefficients.1
  obtain ⟨y1,y2,y3,y4,h1,h2,h3,h4⟩ :=
    LongitudinalSpan.right_fraction_columns V oneW (frame 1) (frame 2) (frame 3)
  have ymem : Yw ∈ B := by
    apply table
    intro i
    fin_cases i
    · change ofWeyl (Yw*1) ∈ V
      simpa using y1
    exacts [y2,y3,y4]
  have hmem : Hw ∈ B := by
    apply table
    intro i
    fin_cases i
    · change ofWeyl (Hw*1) ∈ V
      simpa using h1
    exacts [h2,h3,h4]
  obtain ⟨x,q,p,z⟩ := TableCriterion.right B P (fun hn ha hab => divB hn ha hab) inside table im rmem ymem hmem
  have gens (i : Fin 2 ⊕ Fin 2) : ofWeyl (gen i) ∈ M := by
    rcases i with i|i <;> fin_cases i
    exacts [x,q,p,z]
  have allM := fraction_subring_eq_top M (fun _ h => inverse_mem V acts h) constants gens
  apply top_unique
  intro t _
  have ht : t ∈ M := allM ▸ Subring.mem_top t
  simpa using ht 1 oneF

set_option maxHeartbeats 1600000 in
theorem left_upper :
    letI := Module.compHom F phiFraction
    Submodule.span F (Set.range (fun i => ofWeyl (leftFamily i))) = ⊤ := by
  let := Module.compHom F phiFraction
  let e : Fin 4 → F := fun i => ofWeyl (leftFamily i)
  let V := Submodule.span F (Set.range e)
  let M := rightMultipliers V
  let : Module.Finite F V := Module.Finite.span_of_finite _ (Set.finite_range e)
  have acts (c x a : F) : (phiFraction c*x)*a = phiFraction c*(x*a) := mul_assoc ..
  have frame (i : Fin 4) : e i ∈ V := Submodule.subset_span ⟨i,rfl⟩
  have oneW : ofWeyl (1 : W) ∈ V := frame 0
  have oneF : (1:F) ∈ V := by simpa using oneW
  have constants (c : ℂ) : ofWeyl (algebraMap ℂ W c) ∈ M := by
    intro x hx
    rw [←(scalar_commutes_fraction c x).eq]
    have h := V.smul_mem (ofWeyl (algebraMap ℂ W c)) hx
    change phiFraction (ofWeyl (algebraMap ℂ W c)) * x ∈ V at h
    simpa only [phiFraction_extends,phi.commutes] using h
  let B := pre M constants
  let P := LongitudinalSpan.leftPreimage V
  have divB {a b : W} (ne : a ≠ 0) (ha : a ∈ B) (hab : a*b ∈ B) : b ∈ B := by
    let _ := AlgebraicAnalysis.Weyl.Simplicity.isSimpleRing_weylAlg ℂ 2
    exact cancel M constants (fun _ h => inverse_right_mem V acts h)
      (fun hz => ne (ofWeyl.injective (hz.trans ofWeyl.map_zero.symm))) ha hab
  have inside (w : W) (hw : w ∈ B) : w ∈ P := by
    change ofWeyl w ∈ M at hw
    change ofWeyl w ∈ V
    simpa using hw 1 oneF
  have table (w : W) (cols : ∀ i, leftFamily i*w ∈ P) : w ∈ B := by
    change ofWeyl w ∈ M
    apply right_multiplier_of_table (J := F) e acts (ofWeyl w)
    intro i
    have col := cols i
    change ofWeyl (leftFamily i*w) ∈ V at col
    rw [map_mul] at col
    exact col
  have im (w : W) (hw : w ∈ P) (j : W) (hj : j ∈ phi.range) : j*w ∈ P :=
    LongitudinalSpan.lmul V hw hj
  have rmem : Rw ∈ B := by
    apply table
    intro i
    have comm := r_family_left i
    rw [←comm]
    exact im _ (frame i) _ LongitudinalSpan.image_coefficients.1
  obtain ⟨y1,y2,y3,y4,h1,h2,h3,h4⟩ :=
    LongitudinalSpan.left_fraction_columns V oneW (frame 1) (frame 2) (frame 3)
  have ymem : Yw ∈ B := by
    apply table
    intro i
    fin_cases i
    · change ofWeyl (1*Yw) ∈ V
      simpa using y1
    exacts [y2,y3,y4]
  have hmem : Hp ∈ B := by
    apply table
    intro i
    fin_cases i
    · change ofWeyl (1*Hp) ∈ V
      simpa using h1
    exacts [h2,h3,h4]
  obtain ⟨x,q,p,z⟩ := TableCriterion.left B P (fun hn ha hab => divB hn ha hab) inside table im rmem ymem hmem
  have gens (i : Fin 2 ⊕ Fin 2) : ofWeyl (gen i) ∈ M := by
    rcases i with i|i <;> fin_cases i
    exacts [x,q,p,z]
  have allM := fraction_subring_eq_top M (fun _ h => inverse_right_mem V acts h) constants gens
  apply top_unique
  intro t _
  have ht : t ∈ M := allM ▸ Subring.mem_top t
  simpa using ht 1 oneF

#print axioms right_upper
#print axioms left_upper
end
end RankTwoAudit.UpperBounds
