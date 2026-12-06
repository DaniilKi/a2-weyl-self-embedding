import CubicChartGerm

namespace CubicComponentBalance.Chart
open MvPolynomial PowerSeries
noncomputable section

def chartFlow : Derivation ℚ A A := (-(1/3 : ℚ)) • tangent

private theorem third_cancel : (MvPolynomial.C (1/3 : ℚ) : A)*3=1 := by
  rw [← map_ofNat (MvPolynomial.C : ℚ →+* A) 3,← map_mul]; norm_num

private theorem flow_x : chartFlow x = -x^2 := by
  change (-(1/3 : ℚ)) • tangent x = _
  rw [tangent_x,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_neg]
  linear_combination -x^2*third_cancel

private theorem flow_q : 3*chartFlow q = -2+6*x*q := by
  change 3*((-(1/3 : ℚ)) • tangent q) = _
  rw [tangent_q,Algebra.smul_def,MvPolynomial.algebraMap_eq,map_neg]
  linear_combination (6*x*q-2)*third_cancel

variable {K : Type*} [Field K] [CharZero K]

theorem chartGerm_q (r a : K) : chartGerm r a q =
    PowerSeries.C (3 : K)⁻¹*(2*lineParameter a-PowerSeries.C r*(lineParameter a)^2) := by simp [chartGerm,q]

private theorem three_unit (K : Type*) [Field K] [CharZero K] :
    (3 : PowerSeries K)*PowerSeries.C (3 : K)⁻¹=1 := by
  rw [← map_ofNat (PowerSeries.C (R := K)) 3,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]

theorem germ_relation (r a : K) : 3*chartGerm r a q = 2*lineParameter a-PowerSeries.C r*(lineParameter a)^2 := by
  rw [chartGerm_q,← mul_assoc,three_unit,one_mul]

theorem germ_base (r a : K) (ha : a ≠ 0) : chartGerm r a (x*y) = PowerSeries.C r := by
  let t := lineParameter a
  let X := chartGerm r a x
  let Q := chartGerm r a q
  have prod : X*t=1 := by simpa only [X,t,chartGerm_x] using PowerSeries.inv_mul_cancel _ (line_unit ha)
  have rel : 3*Q=2*t-PowerSeries.C r*t^2 := germ_relation _ _
  simp only [y,map_mul,map_sub,map_ofNat]
  change X*(2-3*X*Q) = _
  linear_combination -X^2*rel + (PowerSeries.C r*(X*t+1)-2*X)*prod

private theorem germ_flow_q (r a : K) (ha : a ≠ 0) :
    derivative (chartGerm r a q) = chartGerm r a (chartFlow q) := by
  let t := lineParameter a
  let X := chartGerm r a x
  let Q := chartGerm r a q
  have prod : X*t=1 := by simpa only [X,t,chartGerm_x] using PowerSeries.inv_mul_cancel _ (line_unit ha)
  have rel : 3*Q=2*t-PowerSeries.C r*t^2 := germ_relation _ _
  have dt : derivative t = 1 := by simp [t,lineParameter]
  have d2 : derivative (2 : PowerSeries K) = 0 := derivative.map_natCast 2
  have d3 : derivative (3 : PowerSeries K) = 0 := derivative.map_natCast 3
  have dr := congrArg derivative rel
  simp only [map_sub,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,d2,d3,dt,derivative_C,
    mul_zero,mul_one,add_zero,two_nsmul] at dr
  have eqn := congrArg (chartGerm r a) flow_q
  simp only [map_mul,map_add,map_neg,map_ofNat] at eqn
  apply (isUnit_iff_exists_inv.mpr ⟨_,three_unit K⟩).mul_left_cancel
  change 3*derivative Q = _
  rw [eqn,dr]
  change _ = -2+6*X*Q
  linear_combination -2*X*rel + (2*PowerSeries.C r*t-4)*prod

theorem chartGerm_flow (r a : K) (ha : a ≠ 0) (b : A) :
    derivative (chartGerm r a b) = chartGerm r a (chartFlow b) := by
  have generator (i : Fin 2) : derivative (chartGerm r a (MvPolynomial.X i)) =
      chartGerm r a (chartFlow (MvPolynomial.X i)) := by
    fin_cases i
    · change derivative (chartGerm r a x) = chartGerm r a (chartFlow x)
      rw [flow_x,map_neg,map_pow,chartGerm_x,derivative_inv']
      simp [lineParameter]
    · exact germ_flow_q r a ha
  induction b using MvPolynomial.induction_on with
  | C c =>
    rw [show chartFlow (MvPolynomial.C c) = 0 from chartFlow.map_algebraMap c,map_zero]
    simp only [chartGerm,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
    exact derivative_C
  | add b c hb hc => rw [map_add,map_add,hb,hc,map_add,map_add]
  | mul_X b i hb =>
    rw [map_mul,Derivation.leibniz,Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul,hb,generator]

end
end CubicComponentBalance.Chart

