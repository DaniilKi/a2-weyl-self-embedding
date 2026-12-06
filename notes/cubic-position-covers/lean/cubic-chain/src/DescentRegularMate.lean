import CubicPrincipalPullback

namespace CubicDescentAssembly
open CubicPrincipalCoefficient CubicScaledOre PowerSeries
noncomputable section

private theorem unit_bracket_after_two {R : Type*} [Ring R] {u T : R}
    (h : bracket u T=1) (n : ℕ) : diff u (n+2) T=0 := by
  induction n with
  | zero =>
    change bracket u (bracket u T)=0
    rw [h]
    change 1*u-u*1=0
    simp
  | succ n ih =>
    change bracket u (diff u (n+2) T)=0
    rw [ih,map_zero]

/-- A polynomial differential expression with finite regular coefficients
cannot differentiate its own coordinate to one unless the coordinate
Jacobian is a unit of the regular coefficient ring. -/
theorem regular_mate_requires_unit {A R : Type*} [CommRing A] [DivisionRing R] [CharZero R]
    (f : A →+* R) (inj : Function.Injective f) (x b : A) (bn : b ≠ 0) (D : R)
    (jac : bracket (f x) D=f b) (a : ℕ → A) (j : ℕ)
    (mate : bracket (f x) (∑ i ∈ Finset.range (j+1), f (a i)*D^i)=1) : IsUnit b := by
  have central (y : A) : bracket (f x) (f y)=0 :=
    sub_eq_zero.mpr ((Commute.all y x).map f).eq
  induction j with
  | zero =>
    simp only [Nat.zero_add,Finset.sum_range_one,pow_zero,mul_one,central] at mate
    exact (zero_ne_one mate).elim
  | succ j ih =>
    by_cases last : a (j+1)=0
    · apply ih
      simpa only [Finset.sum_range_succ (n := j+1),last,map_zero,zero_mul,add_zero] using mate
    · have lead := principal (f x) D (f b) jac (central _) (fun i => f (a i)) (fun i => central _) (j+1)
      cases j with
      | zero =>
        change bracket (f x) _ = _ at lead
        rw [mate] at lead
        have h : f (a 1*b)=f 1 := by simpa [map_mul] using lead.symm
        exact IsUnit.of_mul_eq_one_right (a 1) (inj h)
      | succ n =>
        rw [unit_bracket_after_two mate n,nsmul_eq_mul] at lead
        have an := (map_ne_zero_iff f inj).mpr last
        have beta := (map_ne_zero_iff f inj).mpr bn
        have fact : (((n+2).factorial : ℕ) : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
        exact (mul_ne_zero an (mul_ne_zero fact (pow_ne_zero _ beta)) lead.symm).elim

/-- The local geometric consequence used after affine birational descent.
At any monomial point of index ≥2, no finite regular operator has unit
commutator with the target coordinate itself. -/
theorem ramified_coordinate_has_no_regular_mate {K : Type*} [Field K] [CharZero K]
    (m e : ℕ) (ram : 2 ≤ e) (a : ℕ → PowerSeries K) (j : ℕ) :
    bracket (localCoordinate K m^e) (localOperator m a j) ≠ 1 := by
  let f := seriesEmbedding (K := K) m
  letI : CharZero (LocalDivision K m) := charZero_of_injective_ringHom (f := f.comp C)
    ((seriesEmbedding_injective m).comp (C_injective (R := K)))
  let b : PowerSeries K := C (e : K)*X^(e-1)
  have su : f (X^e)=localCoordinate K m^e := map_pow _ _ _
  have jac := localDerivative_on_series (K := K) m (X^e)
  have db : derivative (X^e : PowerSeries K)=b := by
    dsimp [b]
    rw [derivative_pow,derivative_X,mul_one,map_natCast]
  rw [db] at jac
  have en : (e : K) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  have bn : b ≠ 0 := mul_ne_zero ((map_ne_zero_iff C C_injective).mpr en) (pow_ne_zero _ X_ne_zero)
  intro mate
  have unit := regular_mate_requires_unit f (seriesEmbedding_injective m) (X^e) b bn
    (localDerivative K m) jac a j (by rwa [su])
  have residue := unit.map (constantCoeff (R := K))
  have zr : constantCoeff b=0 := by simp [b,show e-1 ≠ 0 by omega]
  rw [zr] at residue
  exact not_isUnit_zero residue

#print axioms regular_mate_requires_unit
#print axioms ramified_coordinate_has_no_regular_mate
end
end CubicDescentAssembly
