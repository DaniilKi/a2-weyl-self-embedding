import CubicAmbientChart

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis.DifferentialOperators
noncomputable section

/-- The vector field V is a first-order operator and differentiates at fixed r. -/
def tangentOperator : longitudinal := by
  refine ⟨tangent.toLinearMap, ⟨⟨1, derivation_mem_order_one tangent⟩, ?_⟩⟩
  apply (Subalgebra.mem_centralizer_iff ℚ).mpr
  rintro _ rfl
  apply LinearMap.ext
  intro b
  change x*y*tangent b = tangent ((x*y)*b)
  rw [Derivation.leibniz, tangent_parameter]
  simp [smul_eq_mul]

/-- On the rational generic fibre t=1/x and ∂t=−V/3. -/
def genericPosition : Ambient := (embedChart (coefficient x))⁻¹
def genericDerivative : Ambient := embedChart ((-(1/3 : ℚ)) • tangentOperator)

/-- The position field ℚ(x,q) embedded by multiplication operators. -/
def positionField : Subfield Ambient := Subfield.closure (Set.range (embedChart.comp coefficient.toRingHom))

def positionDerivative (a : Ambient) : Ambient := genericDerivative*a-a*genericDerivative

theorem derivative_on_chart (a : A) : positionDerivative (embedChart (coefficient a)) =
    embedChart (coefficient ((-(1/3 : ℚ)) • tangent a)) := by
  unfold positionDerivative genericDerivative
  rw [← map_mul, ← map_mul, ← map_sub]
  apply congrArg embedChart
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  change (-(1/3 : ℚ)) • tangent (a*b) - a*((-(1/3 : ℚ)) • tangent b) =
    ((-(1/3 : ℚ)) • tangent a)*b
  rw [Derivation.leibniz]
  simp only [smul_eq_mul, Algebra.smul_def]
  ring

private theorem commute_closure {s : Set Ambient} {a b : Ambient}
    (ha : ∀ v ∈ s, Commute a v) (hb : b ∈ Subfield.closure s) : Commute a b := by
  induction hb using Subfield.closure_induction with
  | mem z hz => exact ha z hz
  | one => exact Commute.one_right _
  | add _ _ _ _ ih jh => exact ih.add_right jh
  | mul _ _ _ _ ih jh => exact ih.mul_right jh
  | neg _ _ ih => exact ih.neg_right
  | inv _ _ ih => exact ih.inv_right₀

theorem positions_commute {a b : Ambient} (ha : a ∈ positionField) (hb : b ∈ positionField) :
    Commute a b := by
  apply commute_closure _ hb
  rintro _ ⟨u,rfl⟩
  apply Commute.symm
  apply commute_closure _ ha
  rintro _ ⟨v,rfl⟩
  exact (Commute.all u v).map (embedChart.comp coefficient.toRingHom)

theorem positionDerivative_mem {z : Ambient} (hz : z ∈ positionField) :
    positionDerivative z ∈ positionField := by
  induction hz using Subfield.closure_induction with
  | mem z hz =>
    obtain ⟨a,rfl⟩ := hz
    change positionDerivative (embedChart (coefficient a)) ∈ positionField
    rw [derivative_on_chart]
    exact Subfield.subset_closure ⟨_,rfl⟩
  | one => simp [positionDerivative]
  | add u v _ _ hu hv =>
    convert positionField.add_mem hu hv using 1 <;> unfold positionDerivative <;> noncomm_ring
  | neg u _ hu =>
    convert positionField.neg_mem hu using 1 <;> unfold positionDerivative <;> noncomm_ring
  | mul u v hu hv hdu hdv =>
    convert positionField.add_mem (positionField.mul_mem hdu hv) (positionField.mul_mem hu hdv)
      using 1 <;> unfold positionDerivative <;> noncomm_ring
  | inv u hu hdu =>
    by_cases h : u = 0
    · simp [h, positionDerivative]
    have he : positionDerivative u⁻¹ = -(u⁻¹*positionDerivative u*u⁻¹) := by
      simp only [positionDerivative, mul_sub, sub_mul, mul_assoc, mul_inv_cancel₀ h, mul_one,
        inv_mul_cancel_left₀ h, neg_sub]
    rw [he]
    exact positionField.neg_mem (positionField.mul_mem
      (positionField.mul_mem (positionField.inv_mem hu) hdu) (positionField.inv_mem hu))

/-- Pull back ∂u along the rational position map and add a scalar twist. -/
def twistedMomentum (u h : Ambient) : Ambient := (positionDerivative u)⁻¹*(genericDerivative+h)

theorem twisted_unit_relation {u h : Ambient} (hu : u ∈ positionField) (hh : h ∈ positionField)
    (hn : positionDerivative u ≠ 0) : twistedMomentum u h*u-u*twistedMomentum u h = 1 := by
  have hc := (positions_commute hu (positionField.inv_mem (positionDerivative_mem hu))).eq
  have ht := (positions_commute hh hu).eq
  unfold twistedMomentum
  rw [← mul_assoc u, hc, mul_assoc, mul_assoc, ← mul_sub]
  have eqn : (genericDerivative+h)*u-u*(genericDerivative+h) = positionDerivative u := by
    unfold positionDerivative
    rw [add_mul, mul_add, ht]; abel
  rw [eqn, inv_mul_cancel₀ hn]

private theorem x_operator_nonzero : embedChart (coefficient x) ≠ 0 := by
  intro h
  have e := embedChart_injective (h.trans embedChart.map_zero.symm)
  have h1 := congrArg (fun T : longitudinal => T.val 1) e
  change x*1 = 0 at h1
  simp [x] at h1

/-- The generic coordinates recover the whole position field. In particular,
quantifying twists over this subfield quantifies all rational functions of r,t. -/
theorem generic_coordinates_generate_positions :
    positionField = Subfield.closure {embedChart (coefficient (x*y)), genericPosition} := by
  let F := embedChart.comp coefficient.toRingHom
  let S := Subfield.closure ({F (x*y), genericPosition} : Set Ambient)
  have hr : F (x*y) ∈ S := Subfield.subset_closure (by simp)
  have ht : genericPosition ∈ S := Subfield.subset_closure (by simp)
  have hx : F x ∈ S := by simpa [genericPosition,F] using S.inv_mem ht
  have hc (c : ℚ) : F (MvPolynomial.C c) ∈ S := by
    let M := S.comap (F.comp MvPolynomial.C)
    exact (show c ∈ M by simpa using SubfieldClass.ratCast_mem M c)
  have eqn : (MvPolynomial.C (1/3 : ℚ) : A)*(2*x-x*y) = q*x^2 := by
    have h3 : (MvPolynomial.C (1/3 : ℚ) : A)*3 = 1 := by
      rw [← map_ofNat (MvPolynomial.C : ℚ →+* A) 3, ← map_mul]; norm_num
    rw [y]; linear_combination (q*x^2)*h3
  have hq : F q ∈ S := by
    have he : F (q*x^2) ∈ S := by
      rw [← eqn, map_mul, map_sub, map_mul, map_ofNat]
      exact S.mul_mem (hc _) (S.sub_mem (S.mul_mem (by norm_num) hx) hr)
    rw [map_mul, map_pow] at he
    simpa [mul_assoc, pow_ne_zero 2 x_operator_nonzero, F] using
      S.mul_mem he (S.inv_mem (S.pow_mem hx 2))
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    rintro _ ⟨a,rfl⟩
    change F a ∈ S
    induction a using MvPolynomial.induction_on with
    | C c => exact hc c
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]; apply S.mul_mem ha
      fin_cases i
      · exact hx
      · exact hq
  · apply Subfield.closure_le.mpr
    rintro a (rfl | rfl)
    · exact Subfield.subset_closure ⟨_,rfl⟩
    · exact positionField.inv_mem (Subfield.subset_closure ⟨x,rfl⟩)

theorem derivative_before_inversion :
    genericDerivative*embedChart (coefficient x) - embedChart (coefficient x)*genericDerivative =
      -(embedChart (coefficient x))^2 := by
  unfold genericDerivative
  rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, ← map_neg]
  apply congrArg embedChart
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  change (-(1/3 : ℚ)) • tangent (x*b) - x*((-(1/3 : ℚ)) • tangent b) = -(x*(x*b))
  rw [Derivation.leibniz, tangent_x]
  simp only [smul_eq_mul, Algebra.smul_def, map_neg]
  have h3 : (algebraMap ℚ A (1/3))*3 = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 3, ← map_mul]; norm_num
  linear_combination -(x^2*b)*h3

theorem derivative_position_relation :
    genericDerivative*genericPosition - genericPosition*genericDerivative = 1 := by
  let X := embedChart (coefficient x)
  have hx : X ≠ 0 := x_operator_nonzero
  have h : genericDerivative*X-X*genericDerivative = -X^2 := derivative_before_inversion
  change genericDerivative*X⁻¹-X⁻¹*genericDerivative = 1
  apply mul_left_cancel₀ hx
  apply mul_right_cancel₀ hx
  rw [mul_sub, sub_mul]
  simp only [← mul_assoc, mul_inv_cancel₀ hx, one_mul, mul_one]
  rw [mul_assoc (X*genericDerivative), inv_mul_cancel₀ hx, mul_one]
  rw [← neg_sub, h, neg_neg, pow_two]

end
end CubicComponentBalance.Chart
