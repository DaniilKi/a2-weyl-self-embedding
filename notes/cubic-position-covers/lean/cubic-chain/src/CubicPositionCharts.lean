import CubicLineSpecialization

namespace CubicComponentBalance.Chart.SourceGerm
open CubicRamification PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem quotient_unit {L : Type*} [Field L] (φ : PowerSeries K →+* L) (p q : PowerSeries K)
    (unit : constantCoeff q ≠ 0) : φ p / φ q = φ (p*q⁻¹) := by
  have eqn := congrArg φ (PowerSeries.mul_inv_cancel q unit)
  rw [map_mul,map_one] at eqn
  have nz : φ q ≠ 0 := left_ne_zero_of_mul (eqn ▸ one_ne_zero)
  rw [map_mul,div_eq_mul_inv]
  have id : (φ q)⁻¹ = φ q⁻¹ := by
    apply mul_left_cancel₀ nz
    rw [mul_inv_cancel₀ nz,eqn]
  rw [id]

private theorem series_quotient (c : SourceGerm K) (p q : Polynomial K) (unit : q.eval c.a ≠ 0) :
    series K ((germ c.a p).subst c.T) / series K ((germ c.a q).subst c.T) =
      series K ((germ c.a p * (germ c.a q)⁻¹).subst c.T) := by
  let sub : PowerSeries K →+* PowerSeries K := (substAlgHom (R := K) c.ht).toRingHom.copy
    (fun f => f.subst c.T) (coe_substAlgHom c.ht).symm
  let φ := (series K).comp sub
  have nz : constantCoeff (germ c.a q) ≠ 0 := by
    simpa only [germ,Polynomial.constantCoeff_coe,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,zero_add] using unit
  exact quotient_unit φ (germ c.a p) (germ c.a q) nz

/-- At a finite value, the actual rational position has a local expansion
value + k z^e with e equal to the multiplicity of its specialized fibre. -/
theorem finite_position_chart {r a : K} (hr : Transcendental ℚ r) (ha : a ≠ 0) (u : positionField) :
    let v := positionLineEquiv u
    let p := v.num.map (baseValue r hr)
    let q := v.denom.map (baseValue r hr)
    let b := p.eval a / q.eval a
    q.eval a ≠ 0 → p - Polynomial.C b*q ≠ 0 →
      ∃ (c : SourceGerm K) (k : K), c.r=r ∧ c.a=a ∧ k ≠ 0 ∧
        meromorphicGerm c.onRegular c.onRegular_injective u =
          series K (C b + C k*X^((p-Polynomial.C b*q).rootMultiplicity a)) := by
  intro v p q b hq hf
  obtain ⟨c,cr,ca,k,hk,H⟩ := finite_parameter hr ha p q hq hf
  refine ⟨c,k,cr,ca,hk,?_⟩
  subst r; subst a
  have eqn := c.rational_position_germ u
  change meromorphicGerm _ _ u = series K ((germ c.a p).subst c.T) / series K ((germ c.a q).subst c.T) at eqn
  rw [eqn,c.series_quotient p q hq]
  rw [PowerSeries.subst_sub c.ht,PowerSeries.subst_C] at H
  congr 1
  exact (sub_eq_iff_eq_add.mp H).trans (add_comm _ _)

/-- At a pole the reciprocal local expansion is k z^e with e the actual
multiplicity of the reduced denominator. -/
theorem pole_position_chart {r a : K} (hr : Transcendental ℚ r) (ha : a ≠ 0) (u : positionField) :
    let v := positionLineEquiv u
    let p := v.num.map (baseValue r hr)
    let q := v.denom.map (baseValue r hr)
    q.eval a = 0 → ∃ (c : SourceGerm K) (k : K), c.r=r ∧ c.a=a ∧ k ≠ 0 ∧
      (meromorphicGerm c.onRegular c.onRegular_injective u)⁻¹ = series K (C k * X^(q.rootMultiplicity a)) := by
  intro v p q pole
  have cop : IsCoprime p q := (v.isCoprime_num_denom).map (Polynomial.mapRingHom (baseValue r hr))
  have nq : q ≠ 0 := (Polynomial.map_ne_zero_iff (baseValue r hr).injective).mpr v.denom_ne_zero
  obtain ⟨c,cr,ca,k,hk,H⟩ := pole_parameter hr ha p q cop pole nq
  refine ⟨c,k,cr,ca,hk,?_⟩
  subst r; subst a
  have pn : p.eval c.a ≠ 0 := by
    intro root
    obtain ⟨f,g,id⟩ := cop
    have h := congrArg (Polynomial.eval c.a) id
    simp only [Polynomial.eval_add,Polynomial.eval_mul,root,pole,mul_zero,add_zero,Polynomial.eval_one] at h
    exact zero_ne_one h
  have eqn := c.rational_position_germ u
  change meromorphicGerm _ _ u = series K ((germ c.a p).subst c.T) / series K ((germ c.a q).subst c.T) at eqn
  rw [eqn,inv_div,c.series_quotient q p pn,H]

/-- Every interior point of a positive-degree embedded cover has an actual
finite or reciprocal monomial chart. The index is the root multiplicity of
the reduced fibre polynomial after extension of the base constants. -/
theorem position_chart_at_point {r a : K} (hr : Transcendental ℚ r) (ha : a ≠ 0) (u : positionField) :
    let v := positionLineEquiv u
    let p := v.num.map (baseValue r hr)
    let q := v.denom.map (baseValue r hr)
    let b := p.eval a / q.eval a
    0 < max v.num.natDegree v.denom.natDegree →
      ∃ (c : SourceGerm K) (k : K), c.r=r ∧ c.a=a ∧ k ≠ 0 ∧
      ((q.eval a ≠ 0 ∧ meromorphicGerm c.onRegular c.onRegular_injective u =
        series K (C b + C k*X^((p-Polynomial.C b*q).rootMultiplicity a))) ∨
       (q.eval a = 0 ∧ (meromorphicGerm c.onRegular c.onRegular_injective u)⁻¹ =
        series K (C k*X^(q.rootMultiplicity a)))) := by
  intro v p q b deg
  by_cases pole : q.eval a = 0
  · obtain ⟨c,k,cr,ca,hk,H⟩ := pole_position_chart hr ha u pole
    exact ⟨c,k,cr,ca,hk,Or.inr ⟨pole,H⟩⟩
  · have nonzero : p-Polynomial.C b*q ≠ 0 := by
      intro hz
      have eqn := sub_eq_zero.mp hz
      have cop : IsCoprime q p := v.isCoprime_num_denom.symm.map (Polynomial.mapRingHom (baseValue r hr))
      have qz := Polynomial.natDegree_eq_zero_of_isUnit (cop.isUnit_of_dvd ⟨Polynomial.C b,eqn.trans (mul_comm _ _)⟩)
      have bound := Polynomial.natDegree_C_mul_le b q
      rw [← eqn,qz] at bound
      have dn : p.natDegree = v.num.natDegree := Polynomial.natDegree_map_eq_of_injective (baseValue r hr).injective _
      have dd : q.natDegree = v.denom.natDegree := Polynomial.natDegree_map_eq_of_injective (baseValue r hr).injective _
      omega
    obtain ⟨c,k,cr,ca,hk,H⟩ := finite_position_chart hr ha u pole nonzero
    exact ⟨c,k,cr,ca,hk,Or.inl ⟨pole,H⟩⟩

end
end CubicComponentBalance.Chart.SourceGerm
