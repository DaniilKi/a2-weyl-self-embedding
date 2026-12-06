import AlgebraicAnalysis.Ore.Associativity
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace CubicScaledOre
open AlgebraicAnalysis AlgebraicAnalysis.OreDivision AlgebraicAnalysis.OreAssociativity
open PowerSeries
noncomputable section
variable {K : Type*} [Field K]

/-- The momentum variable Z acts on coefficients by z^(m+1) d/dz. -/
def scaled (K : Type*) [Field K] (m : ℕ) : OreDivisionDerivation (PowerSeries K) where
  toFun f := X^(m+1) * derivative f
  map_zero' := by simp
  map_add' _ _ := by simp [mul_add]
  leibniz' a b := by rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring

abbrev Operators (K : Type*) [Field K] (m : ℕ) := NormalOre (scaled K m)
abbrev cf (m : ℕ) := normalCoefficient (scaled K m)
abbrev Z (K : Type*) [Field K] (m : ℕ) := normalVariable (scaled K m)

/-- Modulo z the Ore relation becomes commutative. This gives an actual
ring homomorphism to the commutative symbol polynomial ring. -/
def symbolTarget (m : ℕ) : OreAmbient (PowerSeries K) (Polynomial K) (scaled K m) where
  embed := Polynomial.C.comp constantCoeff
  x := Polynomial.X
  relation f := by
    change Polynomial.X * Polynomial.C (constantCoeff f) = _ +
      Polynomial.C (constantCoeff (X^(m+1)*derivative f))
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), zero_mul, map_zero,add_zero]
    exact mul_comm _ _

def symbol (m : ℕ) : Operators K m →+* Polynomial K := oreLift _ (symbolTarget m)

@[simp] theorem symbol_cf (m : ℕ) (f : PowerSeries K) :
    symbol m (cf m f) = Polynomial.C (constantCoeff f) := oreLift_coefficient .. 

@[simp] theorem symbol_Z (m : ℕ) : symbol m (Z K m) = Polynomial.X := oreLift_variable ..

private theorem scaled_rotate (m : ℕ) (w : K) (f : PowerSeries K) :
    C (w^m) * (scaled K m) (rescale w f) = rescale w ((scaled K m) f) := by
  have chainRule : derivative (rescale w f) = C w * rescale w (derivative f) := by
    ext n
    simp only [coeff_C_mul, coeff_derivative, coeff_rescale,pow_succ]
    ring
  change C (w^m)*(X^(m+1)*derivative (rescale w f)) = rescale w (X^(m+1)*derivative f)
  rw [chainRule,map_mul,map_pow (rescale w),rescale_X,mul_pow,map_pow,pow_succ (C w)]
  ring

/-- Substitution on the scaled chart: z ↦ wz and Z ↦ w^m Z + B(z).
The coefficient series B may include all higher regular terms. -/
def affineTarget (m : ℕ) (w : K) (B : PowerSeries K) :
    OreAmbient (PowerSeries K) (Operators K m) (scaled K m) where
  embed := (cf m).comp (rescale w)
  x := cf m (C (w^m))*Z K m + cf m B
  relation f := by
    change (cf m (C (w^m))*Z K m + cf m B)*cf m (rescale w f) =
      cf m (rescale w f)*(cf m (C (w^m))*Z K m + cf m B) + cf m (rescale w (scaled K m f))
    rw [add_mul,mul_assoc,normalVariable_mul_coefficient,mul_add,mul_add]
    have commute (a b : PowerSeries K) : cf m a * cf m b = cf m b * cf m a :=
      ((Commute.all a b).map (cf m)).eq
    rw [← mul_assoc,commute (C (w^m)),mul_assoc,commute B,← map_mul,scaled_rotate]
    abel

def affineMap (m : ℕ) (w : K) (B : PowerSeries K) : Operators K m →+* Operators K m :=
  oreLift _ (affineTarget m w B)

/-- The actual operator change induces the affine substitution on the
whole symbol polynomial, independently of its differential order. -/
theorem symbol_affine (m : ℕ) (w : K) (B : PowerSeries K) (T : Operators K m) :
    symbol m (affineMap m w B T) =
      (symbol m T).comp (Polynomial.C (w^m)*Polynomial.X + Polynomial.C (constantCoeff B)) := by
  let F := Polynomial.C (w^m)*Polynomial.X + Polynomial.C (constantCoeff B)
  let G := (Polynomial.eval₂RingHom Polynomial.C F).comp (symbol m)
  have eqn : (symbol m).comp (affineMap m w B) = G := by
    apply RingHom.ext
    intro u
    obtain ⟨v,rfl⟩ := normalForm_surjective (scaled K m) u
    induction v using Polynomial.induction_on' with
    | add a b ha hb => rw [normalForm_add,map_add,map_add,ha,hb]
    | monomial n a =>
      rw [normalForm_monomial,map_mul,map_mul,map_pow,map_pow]
      apply congrArg₂ (· * ·)
      · change symbol m (affineMap m w B (cf m a)) = (Polynomial.eval₂RingHom Polynomial.C F) (symbol m (cf m a))
        rw [symbol_cf]
        rw [show affineMap m w B (cf m a) = cf m (rescale w a) from oreLift_coefficient .., symbol_cf]
        change Polynomial.C (constantCoeff (rescale w a)) = Polynomial.eval₂ Polynomial.C F (Polynomial.C (constantCoeff a))
        rw [Polynomial.eval₂_C,← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
          coeff_zero_eq_constantCoeff_apply]
      · apply congrArg (· ^ n)
        change symbol m (affineMap m w B (Z K m)) = (Polynomial.eval₂RingHom Polynomial.C F) (symbol m (Z K m))
        rw [symbol_Z]
        rw [show affineMap m w B (Z K m) = cf m (C (w^m))*Z K m + cf m B from oreLift_variable ..]
        simp [F]
  exact DFunLike.congr_fun eqn T

end
end CubicScaledOre
