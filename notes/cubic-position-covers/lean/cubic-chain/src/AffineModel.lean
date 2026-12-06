import FiniteModel
import AffineWitness

namespace BirationalBridge
open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Universal
open AlgebraicAnalysis.OreDivision AlgebraicAnalysis.OreAssociativity Polynomial
noncomputable section
variable (K : Type*) [Field K]

local instance normalScalar : Algebra K (IntegralWeyl K) :=
  Weyl.Ore.ScalarAlgebra.normalOreAlgebra (polyDeriv K) (fun _ => derivative_C)

private abbrev px := generator K 1 (.inl 0)
private abbrev pd := generator K 1 (.inr 0)
private abbrev nx := normalCoefficient (polyDeriv K) (X : K[X])
private abbrev nd := normalVariable (polyDeriv K)

private def pairGen : Fin 1 ⊕ Fin 1 → IntegralWeyl K
  | .inl _ => nx K
  | .inr _ => nd K

private theorem respects (i j : Fin 1 ⊕ Fin 1) :
    ringCommutator (pairGen K i) (pairGen K j) = algebraMap K _ (Matrix.J (Fin 1) K i j) := by
  have h : nd K * nx K = nx K * nd K + 1 := by
    rw [nd,nx,normalVariable_mul_coefficient]
    apply congrArg (fun t => nx K * nd K + t)
    change normalCoefficient (polyDeriv K) (derivative (X : K[X])) = 1
    rw [derivative_X,map_one]
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [pairGen,ringCommutator,Matrix.J,h]

private def toNormal : Affine K →ₐ[K] IntegralWeyl K := freeWeylLift _ _ (respects K)

private theorem bracket : pd K * px K = px K * pd K + 1 := by
  have h := freeWeylGenerator_commutator (Matrix.J (Fin 1) K) (.inr 0) (.inl 0)
  change pd K * px K - px K * pd K = _ at h
  rw [show Matrix.J (Fin 1) K (.inr 0) (.inl 0) = 1 by simp [Matrix.J],map_one] at h
  exact sub_eq_iff_eq_add'.mp h

private theorem eval_relation (a : K[X]) : pd K * aeval (px K) a =
    aeval (px K) a * pd K + aeval (px K) a.derivative := by
  induction a using Polynomial.induction_on with
  | C a => simp [Algebra.commutes]
  | add a b ha hb => simp only [map_add,mul_add,add_mul,ha,hb]; abel
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,derivative_mul]
    simp only [map_mul,map_add,aeval_X,derivative_X,mul_one]
    rw [map_mul] at ih
    rw [← mul_assoc,ih,add_mul,mul_assoc _ (pd K),bracket]
    noncomm_ring

private def fromNormal : IntegralWeyl K →+* Affine K :=
  oreLift (polyDeriv K) { embed := (aeval (px K)).toRingHom, x := pd K, relation := eval_relation K }

private def back : IntegralWeyl K →ₐ[K] Affine K :=
  { fromNormal K with
    commutes' c := by
      change fromNormal K (normalCoefficient _ (C c)) = _
      simp [fromNormal] }

/-- The presented rank-one Weyl algebra is the polynomial differential Ore
algebra in every characteristic, including the chosen reduction prime. -/
theorem affine_normal_model :
    ∃ e : Affine K ≃+* IntegralWeyl K,
      e (px K) = nx K ∧ e (pd K) = nd K ∧
      ∀ c : K, e (algebraMap K _ c) = normalCoefficient _ (C c) := by
  have hx : toNormal K (px K) = nx K := freeWeylLift_generator _ _ _ _
  have hd : toNormal K (pd K) = nd K := freeWeylLift_generator _ _ _ _
  have left : (back K).comp (toNormal K) = AlgHom.id K (Affine K) := by
    apply freeWeyl_algHom_ext
    rintro (i|i) <;> fin_cases i
    · change back K (toNormal K (px K)) = px K
      rw [hx]
      change fromNormal K (nx K) = px K
      simp [fromNormal,nx]
    · change back K (toNormal K (pd K)) = pd K
      rw [hd]
      change fromNormal K (nd K) = pd K
      simp [fromNormal,nd]
  have inj : Function.Injective (toNormal K) := fun a b h =>
    calc a = (back K) ((toNormal K) a) := (DFunLike.congr_fun left a).symm
         _ = (back K) ((toNormal K) b) := congrArg _ h
         _ = b := DFunLike.congr_fun left b
  let T := (toNormal K).range
  have xc : nx K ∈ T := ⟨_,hx⟩
  have dc : nd K ∈ T := ⟨_,hd⟩
  have coeff (a : K[X]) : normalCoefficient (polyDeriv K) a ∈ T := by
    induction a using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact T.add_mem ha hb
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
      exact T.mul_mem (T.algebraMap_mem c) (T.pow_mem xc n)
  have sur : Function.Surjective (toNormal K) := by
    intro w
    obtain ⟨q,rfl⟩ := normalForm_surjective (polyDeriv K) w
    change normalForm _ q ∈ T
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [normalForm_add]; exact T.add_mem ha hb
    | monomial n a => rw [normalForm_monomial]; exact T.mul_mem (coeff a) (T.pow_mem dc n)
  exact ⟨RingEquiv.ofBijective (toNormal K).toRingHom ⟨inj,sur⟩, hx, hd, (toNormal K).commutes⟩

end
end BirationalBridge

#print axioms BirationalBridge.affine_normal_model
