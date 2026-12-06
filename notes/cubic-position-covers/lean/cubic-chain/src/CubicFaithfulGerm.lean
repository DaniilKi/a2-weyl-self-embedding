import CubicGermDerivative
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace CubicComponentBalance.Chart
open MvPolynomial PowerSeries
noncomputable section

def regularParameter : regularPositions := ⟨genericPosition,regularInverse⟩
def regularBase : regularPositions := chartToRegular (x*y)

private theorem x_mul_parameter : chartToRegular x * regularParameter = 1 :=
  Subtype.ext (mul_inv_cancel₀ (scalar_ne (by simp [x])))

private theorem parameter_unit : IsUnit regularParameter :=
  isUnit_iff_exists_inv.mpr ⟨chartToRegular x,(mul_comm ..).trans x_mul_parameter⟩

def pencil : A →+* regularPositions :=
  MvPolynomial.eval₂Hom (chartToRegular.comp MvPolynomial.C) ![regularParameter,regularBase]

theorem pencil_x : pencil x = regularParameter := by simp [pencil,x]
theorem pencil_q : pencil q = regularBase := by simp [pencil,q]

def pencilAway : Localization.Away x →+* regularPositions :=
  IsLocalization.Away.lift x (pencil_x ▸ parameter_unit : IsUnit (pencil x))

theorem pencil_chart (b : A) : pencilAway (algebraMap A (Localization.Away x) b) = pencil b :=
  IsLocalization.Away.lift_eq _ _ _

theorem pencil_surjective : Function.Surjective pencilAway := by
  let F := pencilAway.range
  have gen (b : A) : pencil b ∈ F := ⟨_,pencil_chart b⟩
  have t : regularParameter ∈ F := pencil_x ▸ gen x
  have r : regularBase ∈ F := pencil_q ▸ gen q
  have rx : chartToRegular x ∈ F := by
    refine ⟨IsLocalization.Away.invSelf x,?_⟩
    have e := congrArg pencilAway (IsLocalization.Away.mul_invSelf (S := Localization.Away x) x)
    rw [map_mul,map_one,pencil_chart,pencil_x] at e
    exact parameter_unit.mul_left_cancel (e.trans ((mul_comm ..).trans x_mul_parameter).symm)
  have rational (b : ℚ) : chartToRegular (MvPolynomial.C b) ∈ F := by
    simpa [pencil] using gen (MvPolynomial.C b)
  have qeq : 3*chartToRegular q = 2*regularParameter-regularBase*regularParameter^2 := by
    have eqn : regularBase = 2*chartToRegular x - 3*(chartToRegular x)^2*chartToRegular q := by
      simp [regularBase,y,map_mul,map_sub,map_ofNat]; ring
    rw [eqn]
    linear_combination (3*chartToRegular q*(chartToRegular x*regularParameter+1)-2*regularParameter)*(-x_mul_parameter)
  have qmem : chartToRegular q ∈ F := by
    have e : chartToRegular (MvPolynomial.C (1/3 : ℚ))*3 = 1 := by
      let f := chartToRegular.comp (MvPolynomial.C : ℚ →+* A)
      change f (1/3)*3=1
      rw [← map_ofNat f 3,← f.map_mul]; norm_num
    have eqn : chartToRegular q = chartToRegular (MvPolynomial.C (1/3 : ℚ)) *
        (2*regularParameter-regularBase*regularParameter^2) := by rw [← qeq,← mul_assoc,e,one_mul]
    rw [eqn]
    exact F.mul_mem (rational _) (F.sub_mem (F.mul_mem (by norm_num) t) (F.mul_mem r (F.pow_mem t 2)))
  have all_scalar (b : A) : chartToRegular b ∈ F := by
    induction b using MvPolynomial.induction_on with
    | C c => exact rational c
    | add b c hb hc => rw [map_add]; exact F.add_mem hb hc
    | mul_X b i hb =>
      rw [map_mul]; apply F.mul_mem hb
      fin_cases i
      · exact rx
      · exact qmem
  intro z
  let f := regularPositions.subtype.comp pencilAway
  have cover : regularPositions ≤ f.range := by
    apply Subring.closure_le.mpr
    rintro b (rfl | ⟨c,rfl⟩)
    · obtain ⟨w,hw⟩ := t
      exact ⟨w,congrArg Subtype.val hw⟩
    · obtain ⟨w,hw⟩ := all_scalar c
      exact ⟨w,congrArg Subtype.val hw⟩
  obtain ⟨w,hw⟩ := cover z.property
  exact ⟨w,Subtype.ext hw⟩

variable {K : Type*} [Field K] [CharZero K]

theorem regularGerm_parameter (r a : K) (ha : a ≠ 0) :
    regularGerm r a ha regularParameter = lineParameter a := by
  have h := congrArg (regularGerm r a ha) x_mul_parameter
  rw [map_mul,map_one,regularGerm_chart,chartGerm_x] at h
  exact (chartGerm_x r a ▸ chartGerm_x_unit r ha).mul_left_cancel
    (h.trans (PowerSeries.inv_mul_cancel _ (line_unit ha)).symm)

private def pencilConstant (r : K) : MvPolynomial (Fin 1) ℚ →+* K :=
  (Polynomial.aeval r).toRingHom.comp (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).toRingHom

private def pencilSeries (r a : K) : A →+* PowerSeries K :=
  Polynomial.coeToPowerSeries.ringHom.comp ((Polynomial.algEquivAevalXAddC a).toRingHom.comp
    ((Polynomial.mapRingHom (pencilConstant r)).comp (MvPolynomial.finSuccEquiv ℚ 1).toRingHom))

private theorem pencilSeries_injective {r : K} (hr : Transcendental ℚ r) (a : K) :
    Function.Injective (pencilSeries r a) := by
  have inj : Function.Injective (pencilConstant r) :=
    (transcendental_iff_injective.mp hr).comp (MvPolynomial.uniqueAlgEquiv ℚ (Fin 1)).injective
  exact (Polynomial.coe_injective K).comp ((Polynomial.algEquivAevalXAddC a).injective.comp
    ((Polynomial.map_injective _ inj).comp (MvPolynomial.finSuccEquiv ℚ 1).injective))

private theorem pencilSeries_x (r a : K) : pencilSeries r a x = lineParameter a := by
  change (((Polynomial.algEquivAevalXAddC a) (((MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X 0)).map (pencilConstant r))) : PowerSeries K) = _
  rw [MvPolynomial.finSuccEquiv_X_zero]
  simp [lineParameter,add_comm]

private theorem pencilSeries_q (r a : K) : pencilSeries r a q = PowerSeries.C r := by
  change (((Polynomial.algEquivAevalXAddC a) (((MvPolynomial.finSuccEquiv ℚ 1) (MvPolynomial.X (0 : Fin 1).succ)).map (pencilConstant r))) : PowerSeries K) = _
  rw [MvPolynomial.finSuccEquiv_X_succ]
  simp [pencilConstant,MvPolynomial.uniqueAlgEquiv_apply]

private theorem pencil_chart_expansion (r a : K) (ha : a ≠ 0) :
    (regularGerm r a ha).comp pencil = pencilSeries r a := by
  let g := regularGerm r a ha
  apply MvPolynomial.ringHom_ext'
  · exact Subsingleton.elim _ _
  · intro i
    fin_cases i
    · change g (pencil x) = pencilSeries r a x
      rw [pencil_x,pencilSeries_x]; exact regularGerm_parameter r a ha
    · change g (pencil q) = pencilSeries r a q
      rw [pencil_q,pencilSeries_q]
      exact (regularGerm_chart r a ha _).trans (germ_base r a ha)

theorem pencil_injective_at {r : K} (hr : Transcendental ℚ r) :
    Function.Injective pencil := by
  have expansion := pencil_chart_expansion r 1 one_ne_zero
  have inj : Function.Injective ((regularGerm r 1 one_ne_zero).comp pencil) :=
    expansion ▸ pencilSeries_injective hr 1
  intro a b h
  exact inj (congrArg (regularGerm r 1 one_ne_zero) h)

theorem regularGerm_injective {r : K} (hr : Transcendental ℚ r) (a : K) (ha : a ≠ 0) :
    Function.Injective (regularGerm r a ha) := by
  let g := regularGerm r a ha
  have ident := pencil_chart_expansion r a ha
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨w,rfl⟩ := pencil_surjective z
  obtain ⟨n,b,e⟩ := IsLocalization.Away.surj x w
  have h := congrArg pencilAway e
  rw [map_mul,map_pow,pencil_chart,pencil_chart] at h
  have eqn := congrArg g h
  rw [map_mul,show g (pencilAway w)=0 from hz,zero_mul] at eqn
  have zero : b=0 := (pencilSeries_injective hr a) (by rw [← ident]; exact eqn.symm.trans (map_zero _).symm)
  rw [zero,map_zero,pencil_x] at h
  exact (parameter_unit.pow n).mul_right_cancel (h.trans (zero_mul _).symm)

end
end CubicComponentBalance.Chart
