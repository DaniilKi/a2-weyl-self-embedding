import CubicScaledOre
import CubicAffineSymbol

namespace CubicScaledOre
open AlgebraicAnalysis.OreAssociativity PowerSeries
noncomputable section
variable {K : Type*} [Field K]

/-- z^((m+1)i) ∂^i in the scaled variable Z. -/
def scaledDerivative (K : Type*) [Field K] (m : ℕ) : ℕ → Operators K m
  | 0 => 1
  | i+1 => (Z K m - cf m (C ((i*(m+1) : ℕ) : K)*X^m))*scaledDerivative K m i

theorem symbol_scaledDerivative (m : ℕ) (hm : m ≠ 0) (i : ℕ) :
    symbol m (scaledDerivative K m i) = Polynomial.X^i := by
  induction i with
  | zero => simp [scaledDerivative]
  | succ i ih => simp [scaledDerivative, ih, hm, pow_succ']

def shifted (a : ℕ → PowerSeries K) (j m i : ℕ) : PowerSeries K :=
  X ^ ((m+1)*(j-i)) * a i

def clear (a : ℕ → PowerSeries K) (j m : ℕ) : Operators K m :=
  ∑ i ∈ Finset.range (j+1), cf m (shifted a j m i)*scaledDerivative K m i

def tail (h : ℕ) (f : PowerSeries K) : PowerSeries K := PowerSeries.mk (fun n => coeff (n+h) f)

def normalize (a : ℕ → PowerSeries K) (j m h : ℕ) : Operators K m :=
  ∑ i ∈ Finset.range (j+1), cf m (tail h (shifted a j m i))*scaledDerivative K m i

theorem symbol_normalize (a : ℕ → PowerSeries K) (j m h : ℕ) (hm : m ≠ 0) :
    symbol m (normalize a j m h) = CubicDescentBounds.symbolSlice a j (m+1) h := by
  simp only [normalize,CubicDescentBounds.symbolSlice,map_sum,map_mul,symbol_cf,symbol_scaledDerivative _ hm,
    ← coeff_zero_eq_constantCoeff_apply,tail,coeff_mk,zero_add,shifted,coeff_X_pow_mul',
    Polynomial.C_mul_X_pow_eq_monomial]

theorem clear_eq_factor (a : ℕ → PowerSeries K) (j m h : ℕ)
    (below : ∀ t < h, CubicDescentBounds.symbolSlice a j (m+1) t = 0) :
    clear a j m = cf m (X^h)*normalize a j m h := by
  rw [clear,normalize,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_assoc,← map_mul]
  apply congrArg (fun f : PowerSeries K => cf m f * scaledDerivative K m i)
  ext n
  rw [coeff_X_pow_mul']
  by_cases hn : h ≤ n
  · simp [hn,tail,Nat.sub_add_cancel hn]
  · have eqn := congrArg (fun p : Polynomial K => p.coeff i) (below n (Nat.lt_of_not_ge hn))
    have hij : i ≤ j := by simpa using Finset.mem_range.mp hi
    simpa [CubicDescentBounds.coeff_symbolSlice, shifted,coeff_X_pow_mul',hij,hn] using eqn

private theorem cf_left_cancel (m : ℕ) (f : PowerSeries K) (hf : f ≠ 0)
    {U V : Operators K m} (he : cf m f * U = cf m f * V) : U = V := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro p
  have eqn := congrArg (fun T : Operators K m => T.val p) he
  change Polynomial.C f * U.val p = Polynomial.C f * V.val p at eqn
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hf) eqn

/-- The affine action on an actual cleared operator descends to the first
nonempty slice. The factor w^h records the rotation of the common z^h. -/
theorem lowest_slice_affine (a : ℕ → PowerSeries K) (j m h : ℕ) (hm : m ≠ 0)
    (w v : K) (hw : w ≠ 0) (B : PowerSeries K)
    (below : ∀ t < h, CubicDescentBounds.symbolSlice a j (m+1) t = 0)
    (fixed : affineMap m w B (clear a j m) = cf m (C v)*clear a j m) :
    Polynomial.C (w^h) * (CubicDescentBounds.symbolSlice a j (m+1) h).comp
      (Polynomial.C (w^m)*Polynomial.X + Polynomial.C (constantCoeff B)) =
      Polynomial.C v * CubicDescentBounds.symbolSlice a j (m+1) h := by

  rw [clear_eq_factor a j m h below, map_mul,
    show affineMap m w B (cf m (X^h)) = cf m (rescale w (X^h)) from oreLift_coefficient ..,
    map_pow (rescale w),rescale_X,mul_pow,← map_pow C] at fixed
  have H (k : K) : cf m (C k)*cf m (X^h) = cf m (X^h)*cf m (C k) :=
    ((Commute.all (C k) (X^h)).map (cf m)).eq
  rw [map_mul (cf m),H, mul_assoc, ← mul_assoc (cf m (C v)),H,mul_assoc] at fixed
  have canceled := cf_left_cancel m (X^h : PowerSeries K) (pow_ne_zero _ X_ne_zero) fixed
  have eqn := congrArg (symbol m) canceled
  simpa only [map_mul,symbol_cf,constantCoeff_C,symbol_affine,symbol_normalize _ _ _ _ hm] using eqn

end
end CubicScaledOre
