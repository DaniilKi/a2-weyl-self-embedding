import DescentTwoChartTrace

namespace CubicDescentAssembly
namespace ProjectiveShift
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Coefficients of a polynomial chart output, indexed on the Laurent lattice. -/
def extendedCoeff (p : K[X]) (j : ℤ) : K :=
  if j < 0 then 0 else p.coeff j.toNat

/-- The image of each regular monomial is a polynomial in that chart.
An ordered shift acts on z^i in row i+k with coefficient p_k(i).
In the reciprocal chart it acts on s^i in row i-k with coefficient p_k(λ-i). -/
def ChartRegular (rows : ℤ → K[X]) (twist : K) : Prop :=
  (∀ i : ℕ, ∃ p : K[X], ∀ k : ℤ,
    extendedCoeff p ((i : ℤ)+k) = (rows k).eval (i : K)) ∧
  (∀ i : ℕ, ∃ p : K[X], ∀ k : ℤ,
    extendedCoeff p ((i : ℤ)-k) = (rows k).eval (twist-(i : K)))

omit [CharZero K] in
theorem roots_of_chartRegular {rows : ℤ → K[X]} {twist : K}
    (h : ChartRegular rows twist) (m i : ℕ) (hi : i < m) :
    (rows (-(m : ℤ))).eval (i : K) = 0 ∧
    (rows (m : ℤ)).eval (twist-(i : K)) = 0 := by
  obtain ⟨p,hp⟩ := h.1 i
  obtain ⟨q,hq⟩ := h.2 i
  constructor
  · rw [← hp]
    exact if_pos (by omega)
  · rw [← hq]
    exact if_pos (by omega)

/-- Opposite-shift diagonal terms coming from actual regular columns.
Signs and multiplicities are allowed, so the two orientations of a
commutator can be supplied in one finite family. -/
theorem regular_opposite_diagonal_ne_one {ι : Type*} (T : Finset ι)
    (m : ι → ℕ) (a b : ι → ℤ → K[X]) (c : ι → K) (twist : K)
    (ha : ∀ k ∈ T, ChartRegular (a k) twist)
    (hb : ∀ k ∈ T, ChartRegular (b k) twist) :
    let B : ι → K[X] := fun k =>
      ((C (c k) * a k (m k : ℤ)).comp (X+C (-(m k : K)))) * b k (-(m k : ℤ));
    T.sum (fun k => B k - (B k).comp (X+C (m k : K))) ≠ 1 := by
  apply opposite_shift_sum_ne_one T m (fun k => C (c k)*a k (m k : ℤ))
    (fun k => b k (-(m k : ℤ))) twist
  · intro k hk i hi
    exact (roots_of_chartRegular (hb k hk) (m k) i hi).1
  · intro k hk i hi
    simp [eval_mul,(roots_of_chartRegular (ha k hk) (m k) i hi).2]

end
end ProjectiveShift
end CubicDescentAssembly

#print axioms CubicDescentAssembly.ProjectiveShift.roots_of_chartRegular
#print axioms CubicDescentAssembly.ProjectiveShift.regular_opposite_diagonal_ne_one

