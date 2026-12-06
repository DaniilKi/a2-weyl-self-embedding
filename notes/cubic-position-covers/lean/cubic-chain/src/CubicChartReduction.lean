import CubicResiduePair
import CubicCoprimeComponents
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace CubicComponentBalance.Chart
noncomputable section
open MvPolynomial

abbrev A := MvPolynomial (Fin 2) ℚ
def x : A := X 0
def q : A := X 1
def y : A := 2 - 3*x*q

/-- The longitudinal vector field holding r = xy fixed. -/
def tangent : Derivation ℚ A A :=
  (3*x^2) • pderiv 0 + (2-6*x*q) • pderiv 1

theorem tangent_x : tangent x = 3*x^2 := by
  simp [tangent, x, pderiv_X]

theorem tangent_q : tangent q = 2-6*x*q := by
  simp [tangent, q, pderiv_X]

theorem tangent_y : tangent y = -(3*x)*y := by
  have h2 : tangent (2 : A) = 0 := tangent.map_natCast 2
  have h3 : tangent (3 : A) = 0 := tangent.map_natCast 3
  simp [y, h2, h3, tangent_x, tangent_q, Derivation.leibniz, smul_eq_mul]
  ring

theorem tangent_parameter : tangent (x*y) = 0 := by
  rw [Derivation.leibniz, tangent_x, tangent_y]
  simp only [smul_eq_mul]
  ring

def boundary (f : A) : Submodule ℚ A :=
  (Ideal.span {f}).restrictScalars ℚ

/-- Operators preserving the ideal act on the boundary by reduction. -/
def preserving (S : Submodule ℚ A) : Subalgebra ℚ (Module.End ℚ A) where
  carrier := {T | ∀ a ∈ S, T a ∈ S}
  add_mem' h g a ha := S.add_mem (h a ha) (g a ha)
  mul_mem' h g a ha := h _ (g a ha)
  algebraMap_mem' c _ ha := S.smul_mem c ha
  one_mem' _ h := h
  zero_mem' _ _ := S.zero_mem

def reduce (S : Submodule ℚ A) :
    preserving S →ₐ[ℚ] Module.End ℚ (A ⧸ S) where
  toFun T := S.mapQ S T.val (fun _ ha => T.property _ ha)
  map_one' := by ext a; rfl
  map_zero' := by ext a; rfl
  map_add' _ _ := by ext a; rfl
  map_mul' _ _ := by ext a; rfl
  commutes' _ := by ext a; rfl

theorem tangent_preserves (f c : A) (hf : tangent f = c*f) :
    tangent.toLinearMap ∈ preserving (boundary f) := by
  intro a ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (show a ∈ Ideal.span {f} from ha)
  apply Ideal.mem_span_singleton.mpr
  refine ⟨tangent b + b*c, ?_⟩
  change tangent (f*b) = _
  rw [Derivation.leibniz, hf]
  simp only [smul_eq_mul]
  ring

theorem tangent_preserves_both :
    tangent.toLinearMap ∈ preserving (boundary x) ∧
    tangent.toLinearMap ∈ preserving (boundary y) := by
  constructor
  · apply tangent_preserves x (3*x)
    rw [tangent_x]; ring
  · exact tangent_preserves y _ tangent_y

/-- Multiplication by any polynomial coefficient preserves each boundary. -/
theorem coefficient_preserves (a f : A) :
    Algebra.lmul ℚ A a ∈ preserving (boundary f) := by
  intro b hb
  exact (Ideal.span {f}).mul_mem_left a hb

/-- Every finite-order operator on the original coordinate ring commuting with r. -/
def longitudinal : Subalgebra ℚ (Module.End ℚ A) :=
  AlgebraicAnalysis.DifferentialOperators.algebra ⊓
    Subalgebra.centralizer ℚ {Algebra.lmul ℚ A (x*y)}

theorem components_coprime : IsCoprime x y := by
  refine ⟨C (1/2 : ℚ)*(3*q), C (1/2 : ℚ), ?_⟩
  have h2 : 2 * (C (1/2 : ℚ) : A) = 1 := by
    rw [← map_ofNat (C : ℚ →+* A) 2, ← map_mul]; norm_num
  rw [y]
  linear_combination h2

theorem longitudinal_preserves (f : A) (h : f = x ∨ f = y) :
    longitudinal ≤ preserving (boundary f) := by
  intro T hT a ha
  obtain ⟨n, hn⟩ := hT.1
  have hc := ((Subalgebra.mem_centralizer_iff ℚ).mp hT.2 _ (Set.mem_singleton _)).symm
  have hr (v : A) : T ((x*y)*v) = (x*y)*T v := LinearMap.congr_fun hc v
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp (show a ∈ Ideal.span {f} from ha)
  apply Ideal.mem_span_singleton.mpr
  rcases h with rfl | rfl
  · exact preserves_coprime_factor x y components_coprime n T hn hr b
  · exact preserves_coprime_factor y x components_coprime.symm n T hn
      (by simpa only [mul_comm y x] using hr) b

def componentReduction (f : A) (h : f = x ∨ f = y) :
    longitudinal →ₐ[ℚ] Module.End ℚ (A ⧸ boundary f) :=
  (reduce (boundary f)).comp (Subalgebra.inclusion (longitudinal_preserves f h))

theorem residue_nontrivial (f : A) (h : f = x ∨ f = y) : Nontrivial (A ⧸ boundary f) := by
  refine ⟨⟨Submodule.Quotient.mk (1 : A), 0, ?_⟩⟩
  intro he
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero (boundary f)).mp he :
    (1 : A) ∈ Ideal.span {f})
  let point : Fin 2 → ℚ := fun i => if i = 0 then 1 else 2/3
  rcases h with rfl | rfl
  · have e := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) hb
    simp [x] at e
  · have e := congrArg (MvPolynomial.eval point) hb
    norm_num [y, x, q, point, map_ofNat] at e

theorem component_pair_faithful (f : A) (h : f = x ∨ f = y)
    (P Q : longitudinal) (br : Q*P-P*Q = 1) :
    ∃ φ : AlgebraicAnalysis.Weyl.WeylAlg ℚ 1 →ₐ[ℚ] Module.End ℚ (A ⧸ boundary f),
      Function.Injective φ ∧
      φ (AlgebraicAnalysis.Weyl.generator ℚ 1 (.inl 0)) = componentReduction f h P ∧
      φ (AlgebraicAnalysis.Weyl.generator ℚ 1 (.inr 0)) = componentReduction f h Q := by
  let := residue_nontrivial f h
  exact residue_pair_faithful ℚ (componentReduction f h) P Q br

def coefficient : A →ₐ[ℚ] longitudinal :=
  (Algebra.lmul ℚ A).codRestrict longitudinal fun a => by
    refine ⟨AlgebraicAnalysis.DifferentialOperators.multiplication_mem_algebra a, ?_⟩
    apply (Subalgebra.mem_centralizer_iff ℚ).mpr
    rintro _ rfl
    exact ((Commute.all (x*y) a).map (Algebra.lmul ℚ A)).eq

theorem reduce_multiple (f : A) (h : f = x ∨ f = y) (b : A) :
    componentReduction f h (coefficient (f*b)) = 0 := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro a
  apply (Submodule.Quotient.mk_eq_zero (boundary f)).mpr
  exact Ideal.mem_span_singleton.mpr ⟨b*a, mul_assoc f b a⟩

theorem reduce_parameter (f : A) (h : f = x ∨ f = y) :
    componentReduction f h (coefficient (x*y)) = 0 := by
  rcases h with rfl | rfl
  · exact reduce_multiple x _ y
  · rw [mul_comm]; exact reduce_multiple y _ x

theorem reduce_x_zero :
    componentReduction x (Or.inl rfl) (coefficient x) = 0 := by
  simpa using reduce_multiple x (Or.inl rfl) 1

/-- On the other component x has an explicit inverse, multiplication by 3q/2. -/
theorem reduce_x_left_inverse :
    componentReduction y (Or.inr rfl) (coefficient (C (3/2 : ℚ)*q)) *
    componentReduction y (Or.inr rfl) (coefficient x) = 1 := by
  have ident : C (3/2 : ℚ)*q*x = 1-y*C (1/2 : ℚ) := by
    have h3 : C (3/2 : ℚ) = 3 * (C (1/2 : ℚ) : A) := by
      rw [← map_ofNat (C : ℚ →+* A) 3, ← map_mul]; norm_num
    have h2 : 2 * (C (1/2 : ℚ) : A) = 1 := by
      rw [← map_ofNat (C : ℚ →+* A) 2, ← map_mul]; norm_num
    rw [h3, y]
    linear_combination h2
  rw [← map_mul, ← map_mul, ident, map_sub, map_one, map_sub, map_one, reduce_multiple, sub_zero]

end
end CubicComponentBalance.Chart
