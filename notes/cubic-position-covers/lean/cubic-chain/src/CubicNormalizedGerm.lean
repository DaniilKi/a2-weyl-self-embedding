import CubicGermMomentum
import CubicRationalGerm
import CubicTargetJacobian

namespace CubicComponentBalance.Chart.SourceGerm
open PowerSeries CubicScaledOre CubicRamification Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The inverse coordinates needed by the global chart map exist at every
interior point above a finite value of the given rational function. -/
theorem finite_parameter {r : K} (hr : Transcendental ℚ r) {a : K} (ha : a ≠ 0) (p q : K[X])
    (hq : q.eval a ≠ 0) (hn : p-Polynomial.C (p.eval a/q.eval a)*q ≠ 0) :
    ∃ c : SourceGerm K, c.r = r ∧ c.a = a ∧ ∃ k : K, k ≠ 0 ∧
      (germ a p*(germ a q)⁻¹-PowerSeries.C (p.eval a/q.eval a)).subst c.T =
        PowerSeries.C k*PowerSeries.X^((p-Polynomial.C (p.eval a/q.eval a)*q).rootMultiplicity a) := by
  obtain ⟨S,T,k,nz,hs,_,ht,st,ts,h⟩ := rational_monomial_coordinate a p q hq hn
  exact ⟨⟨r,hr,a,ha,S,T,HasSubst.of_constantCoeff_zero' hs,HasSubst.of_constantCoeff_zero' ht,st,ts⟩,rfl,rfl,k,nz,h⟩

theorem pole_parameter {r : K} (hr : Transcendental ℚ r) {a : K} (ha : a ≠ 0) (p q : K[X])
    (cop : IsCoprime p q) (pole : q.eval a = 0) (hq : q ≠ 0) :
    ∃ c : SourceGerm K, c.r = r ∧ c.a = a ∧ ∃ k : K, k ≠ 0 ∧
      (germ a q*(germ a p)⁻¹).subst c.T = PowerSeries.C k*PowerSeries.X^(q.rootMultiplicity a) := by
  obtain ⟨S,T,k,nz,hs,_,ht,st,ts,h⟩ := pole_monomial_coordinate a p q cop pole hq
  exact ⟨⟨r,hr,a,ha,S,T,HasSubst.of_constantCoeff_zero' hs,HasSubst.of_constantCoeff_zero' ht,st,ts⟩,rfl,rfl,k,nz,h⟩

theorem base_constant (c : SourceGerm K) (m : ℕ) :
    c.onPositions m (positionInclusion regularBase) = seriesEmbedding m (PowerSeries.C c.r) := by
  rw [c.onPositions_regular]
  change seriesEmbedding m (((regularGerm _ _ _) (chartToRegular (x*y))).subst _) = _
  rw [regularGerm_chart,germ_base _ _ c.interior,PowerSeries.subst_C]; rfl

private theorem two_generators {D L : Type*} [DivisionRing D] [DivisionRing L] (E : Subfield D)
    (f : E →+* L) (F : Subfield L) (a b z : E) (ha : f a ∈ F) (hb : f b ∈ F)
    (hz : z.val ∈ Subfield.closure ({a.val,b.val} : Set D)) : f z ∈ F := by
  let S := F.comap f
  have incl : Subfield.closure ({a.val,b.val} : Set D) ≤ S.map E.subtype := by
    apply Subfield.closure_le.mpr
    rintro x (rfl | h)
    · exact ⟨a,ha,rfl⟩
    · change x=b.val at h
      exact h ▸ ⟨b,hb,rfl⟩
  obtain ⟨v,hv,eq⟩ := incl hz
  exact (show v = z from Subtype.ext eq) ▸ hv

omit [CharZero K] in
private theorem constant_in_target (m e : ℕ) (he : e ≠ 0) (v : K) :
    seriesEmbedding m (PowerSeries.C v) ∈ targetScalars m e he := by
  apply Subfield.subset_closure
  refine ⟨PowerSeries.C v,?_⟩
  change seriesEmbedding m (expand e he (PowerSeries.C v)) = _
  rw [PowerSeries.expand_C]

private theorem scalar_val {D : Type*} [DivisionRing D] {F E : Subfield D} (h : F ≤ E) (b : F) :
    (Subfield.inclusion h b : D) = b := rfl

private theorem base_val : (positionInclusion regularBase : Ambient) = embedChart (coefficient (x*y)) :=
  (Subring.coe_inclusion regularPositions_le regularBase).trans rfl

private theorem target_member (u : positionField) (b : targetPositions u) :
    (Subfield.inclusion (targetPositions_le u.property) b : Ambient) ∈
      Subfield.closure ({(positionInclusion regularBase : Ambient),u.val} : Set Ambient) := by
  rw [base_val,scalar_val]
  exact b.property

theorem target_coefficients (c : SourceGerm K) (m e : ℕ) (he : e ≠ 0) (u : positionField)
    (hu : c.onPositions m u ∈ targetScalars m e he) (b : targetPositions u) :
    c.onPositions m (Subfield.inclusion (targetPositions_le u.property) b) ∈ targetScalars m e he := by
  have base : c.onPositions m (positionInclusion regularBase) ∈ targetScalars m e he := by
    rw [base_constant]; exact constant_in_target _ _ _ _
  exact two_generators positionField (c.onPositions m) (targetScalars m e he)
    (positionInclusion regularBase) u (Subfield.inclusion (targetPositions_le u.property) b) base hu (target_member u b)

def jacobian (c : SourceGerm K) (m : ℕ) : LocalDivision K m :=
  seriesEmbedding m ((derivative c.S).subst c.T)

theorem derivative_monomial (c : SourceGerm K) (m e : ℕ) (u : positionField)
    (monomial : c.onPositions m u = localCoordinate K m ^ e) :
    c.onPositions m (sourceDerivation u) =
      c.jacobian m * ((e : LocalDivision K m) * localCoordinate K m^(e-1)) := by
  rw [← c.onPositions_derivative m u,monomial]
  let f := (PowerSeries.X : PowerSeries K)^e
  let J := (derivative c.S).subst c.T
  have comm := ((Commute.all f J).map (seriesEmbedding m)).eq
  have deriv := localDerivative_on_series m f
  change localDerivative K m*seriesEmbedding m f-seriesEmbedding m f*localDerivative K m = _ at deriv
  have pos : localCoordinate K m^e = seriesEmbedding m f := (map_pow _ _ _).symm
  rw [pos]
  change seriesEmbedding m J*localDerivative K m*seriesEmbedding m f -
    seriesEmbedding m f*(seriesEmbedding m J*localDerivative K m) = _
  rw [← mul_assoc (seriesEmbedding m f),comm,mul_assoc,mul_assoc,← mul_sub,deriv]
  have formula : derivative f = PowerSeries.C (e : K)*PowerSeries.X^(e-1) := by
    rw [PowerSeries.derivative_pow,PowerSeries.derivative_X,mul_one,map_natCast]
  rw [formula,map_mul,map_natCast,map_natCast,map_pow]; rfl

/-- Identification of the rational momentum with the one used by the local
rotation theorem when the normalized twisting one-form is −B dz/z^(m+1). -/
theorem normalized_momentum (c : SourceGerm K) (m e : ℕ) (he : e ≠ 0) (u h : positionField)
    (hn : positionDerivative u ≠ 0) (monomial : c.onPositions m u = localCoordinate K m^e)
    (B : PowerSeries K) (twist : c.onPositions m h =
      -(c.jacobian m*((localCoordinate K m^(m+1))⁻¹*seriesEmbedding m B))) :
    c.onOperators m (genericMomentum u h) = targetDerivative m e B := by
  rw [c.local_momentum]
  have nz : c.onPositions m (sourceDerivation u) ≠ 0 :=
    (map_ne_zero_iff _ (c.onPositions m).injective).mpr (fun eq => hn (congrArg Subtype.val eq))
  apply mul_left_cancel₀ nz
  rw [mul_inv_cancel_left₀ nz,c.derivative_monomial m e u monomial,mul_assoc,target_scaled_relation _ _ he]
  rw [twist,mul_sub]; rfl


end
end CubicComponentBalance.Chart.SourceGerm

