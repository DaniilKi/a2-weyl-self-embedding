import WeylPowerBasis

/-! The maximal-sum rule for any finite additive expansion, specialized to
the four terms required by the published transfer theorem. -/
namespace RankTwoAudit.GradedLeading
noncomputable section
variable {Γ E A : Type*} [LinearOrder Γ] [AddCommGroup E] [AddCommGroup A]
open scoped Classical

def highest (p : Γ →₀ E) : E :=
  if h : p.support.Nonempty then p (p.support.max' h) else 0

theorem highest_at {p : Γ →₀ E} {g : Γ} (hg : p g ≠ 0)
    (bound : ∀ z, p z ≠ 0 → z ≤ g) : highest p = p g := by
  have mem := Finsupp.mem_support_iff.mpr hg
  have ne : p.support.Nonempty := ⟨g,mem⟩
  have maxeq : p.support.max' ne = g := le_antisymm
    (bound _ (Finsupp.mem_support_iff.mp (p.support.max'_mem ne))) (p.support.le_max' _ mem)
  simp [highest,ne,maxeq]

theorem highest_ne_zero {p : Γ →₀ E} (hp : p ≠ 0) : highest p ≠ 0 := by
  have ne : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => hp (Finsupp.support_eq_empty.mp h))
  simpa [highest,ne] using Finsupp.mem_support_iff.mp (p.support.max'_mem ne)

theorem topSum (expansion : A →+ (Γ →₀ E)) (regular : Function.Injective expansion)
    (x : Fin 4 → A) (hx : ∃ i, x i ≠ 0) :
    ∃ I : Finset (Fin 4), I.Nonempty ∧ (∀ i ∈ I, x i ≠ 0) ∧
      ((∑ i ∈ I, highest (expansion (x i))) ≠ 0 →
        highest (expansion (∑ i, x i)) = ∑ i ∈ I, highest (expansion (x i))) := by
  classical
  let supp := Finset.univ.biUnion fun i => (expansion (x i)).support
  obtain ⟨i,hi⟩ := hx
  have ne : expansion (x i) ≠ 0 := fun h => hi (regular (h.trans expansion.map_zero.symm))
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => ne (Finsupp.support_eq_empty.mp h))
  have sn : supp.Nonempty := ⟨j,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩⟩
  let g := supp.max' sn
  let I := Finset.univ.filter fun i => expansion (x i) g ≠ 0
  have bound (i : Fin 4) (z : Γ) (nz : expansion (x i) z ≠ 0) : z ≤ g :=
    supp.le_max' _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finsupp.mem_support_iff.mpr nz⟩)
  obtain ⟨i,_,him⟩ := Finset.mem_biUnion.mp (supp.max'_mem sn)
  have inI (i : Fin 4) : i ∈ I ↔ expansion (x i) g ≠ 0 := by simp [I]
  refine ⟨I,⟨i,(inI i).mpr (Finsupp.mem_support_iff.mp him)⟩,?_,?_⟩
  · intro i hi h
    exact (inI i).mp hi (by rw [h,map_zero]; rfl)
  · have eq : (∑ i, expansion (x i) g) = ∑ i ∈ I, highest (expansion (x i)) := by
      calc
        _ = ∑ i ∈ I, expansion (x i) g := by
          simp only [I,Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro q _
          by_cases z : expansion (x q) g = 0 <;> simp [z]
        _ = _ := Finset.sum_congr rfl fun i hi => (highest_at ((inI i).mp hi) (bound i)).symm
    intro hn
    have eval (z : Γ) : expansion (∑ i, x i) z = ∑ i, expansion (x i) z := by
      simp [Finsupp.finsetSum_apply]
    rw [←eq,←eval]
    apply highest_at (by rwa [eval,eq])
    intro z nz
    by_contra! lt
    apply nz
    rw [eval]
    exact Finset.sum_eq_zero fun i _ => by
      by_contra h
      exact (not_le_of_gt lt) (bound i z h)

open RankTwo.QuarticSymbol
open Polynomial

section Laurent

/-- The first pair is the transverse order and longitudinal weight.
The last triple is the exponent of r,Y,h in the coefficient at this layer. -/
def stencilGrade (a b m n : ℤ) : (ℤ × ℤ) × (ℤ × ℤ × ℤ) :=
  ((m,3*b+5*n),(a+m-3*n,b+n,n))

theorem stencilGrade_injective {a b m n A B M N : ℤ}
    (same : stencilGrade a b m n = stencilGrade A B M N) :
    a=A ∧ b=B ∧ m=M ∧ n=N := by
  simp only [stencilGrade,Prod.mk.injEq] at same
  omega

theorem stencilGrade_product (a b m n A B M N : ℤ) :
    stencilGrade (a+A) (b+B) (m+M) (n+N) =
      stencilGrade a b m n + stencilGrade A B M N := by
  simp [stencilGrade,Prod.mk_add_mk]
  omega

/-- A proper binomial contraction in the translated Euler polynomial lowers
the lexicographic degree. No bound on derivative or shift order is needed. -/
theorem contraction_lowers (b B m n j l u v : ℤ) (hu : u ≤ j) (hv : v ≤ l)
    (proper : u ≠ j ∨ v ≠ l) :
    m+u < m+j ∨ (m+u = m+j ∧ 3*(b+B)+5*(n+v) < 3*(b+B)+5*(n+l)) := by
  omega

end Laurent

/-- No top layer of the ordered A,B expansion can cancel as a polynomial
in B with coefficients in the rational parameter field. -/
theorem imagePolynomial_injective {K : Type*} [Field K] [CharZero K] (P : K) (hP : P ≠ 0) :
    Function.Injective (Polynomial.aeval (R := K) (value P)) := by
  apply transcendental_iff_injective.mp
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c,h⟩
  have deg := (degree_and_pole P hP).2
  rw [h,RatFunc.intDegree_C] at deg
  omega

private theorem scaled_transcendental {K : Type*} [Field K] (w : RatFunc K)
    (ht : Transcendental K w) (d : K) (hd : d ≠ 0) :
    Transcendental K (w/RatFunc.C d) := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c,hc⟩
  have eq : w = RatFunc.C (c*d) := by
    rw [map_mul]
    exact (div_eq_iff ((_root_.map_ne_zero RatFunc.C).mpr hd)).mp hc
  apply ht
  rw [eq,←RatFunc.algebraMap_eq_C]
  exact isAlgebraic_algebraMap _

private def evalOver {K L M : Type*} [CommRing K] [Field L] [CommRing M] [Algebra L M]
    (coeff : K →+* L) (w : M) : Polynomial K →+* M :=
  (Polynomial.aeval (R := L) w).toRingHom.comp (Polynomial.mapRingHom coeff)

private theorem evalOver_injective {K L M : Type*} [CommRing K] [Field L] [CommRing M] [Algebra L M]
    (coeff : K →+* L) (hc : Function.Injective coeff) (w : M) (hw : Transcendental L w) :
    Function.Injective (evalOver coeff w) :=
  (transcendental_iff_injective.mp hw).comp (Polynomial.map_injective _ hc)

section PhysicalOutput
open RankTwo.Fractions
local instance : Field CoefficientField := RatFunc.instField ℂ
local instance : Field ParameterField := RatFunc.instField CoefficientField
local instance : Field SymbolField := RatFunc.instField ParameterField

private abbrev r := (RatFunc.X : CoefficientField)
private abbrev P := (RatFunc.X : ParameterField)
private abbrev scaledS := P/RatFunc.C (r^2)
private abbrev scaledT := value P/RatFunc.C (5184*RatFunc.C r)

/-- The actual commutative top symbols of R,S,T accept arbitrary source
polynomials injectively. In a fixed D layer this forbids cancellation of
any nonzero homogeneous PBW sum. -/
noncomputable def outputPolynomial :
    Polynomial (Polynomial (Polynomial ℂ)) →+* SymbolField :=
  evalOver (evalOver (algebraMap (Polynomial ℂ) CoefficientField) scaledS) scaledT

theorem outputPolynomial_injective : Function.Injective outputPolynomial := by
  apply evalOver_injective
  · apply evalOver_injective
    · exact RatFunc.algebraMap_injective ℂ
    · exact scaled_transcendental _ RatFunc.transcendental_X _ (pow_ne_zero 2 RatFunc.X_ne_zero)
  · apply scaled_transcendental
    · exact transcendental_iff_injective.mpr (imagePolynomial_injective P RatFunc.X_ne_zero)
    · exact mul_ne_zero (by norm_num) ((_root_.map_ne_zero RatFunc.C).mpr RatFunc.X_ne_zero)
end PhysicalOutput

private theorem const_sub_Xsq_ne {K : Type*} [Field K] (P : K) :
    RatFunc.C P - (RatFunc.X : RatFunc K)^2 ≠ 0 := by
  have pol : (Polynomial.C P - Polynomial.X^2 : Polynomial K) ≠ 0 := by
    intro h
    have bad := congrArg (fun p : Polynomial K => p.coeff 2) h
    simpa using bad
  simpa only [map_sub,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X] using
    RatFunc.algebraMap_ne_zero pol

/-- Successive monomials of fixed longitudinal weight differ, up to a power
of r, by a power of this one transcendental θ. -/
theorem tiedLayer_injective {K : Type*} [Field K] [CharZero K] (P : K) (hP : P ≠ 0) :
    Function.Injective (Polynomial.aeval (R := K)
      (24*(RatFunc.X : RatFunc K)^2/(RatFunc.C P-RatFunc.X^2))) := by
  apply transcendental_iff_injective.mp
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨c,eq⟩
  have cross := (div_eq_iff (const_sub_Xsq_ne P)).mp eq
  have pre : (Polynomial.C 24 * Polynomial.X^2 : Polynomial K) =
      Polynomial.C c * (Polynomial.C P - Polynomial.X^2) := by
    apply RatFunc.algebraMap_injective K
    simpa only [map_mul,map_sub,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X,map_ofNat] using cross
  have low := congrArg (fun q : Polynomial K => q.coeff 0) pre
  have high := congrArg (fun q : Polynomial K => q.coeff 2) pre
  simp at low high
  rcases low with hc|hp
  · subst c
    norm_num at high
  · exact hP hp

/-- Exact longitudinal specialization in the rational field of the quartic.
The parameters are independent; P is a coefficient, v is the rational variable. -/
theorem named_components {K : Type*} [Field K] [CharZero K] (P : K) :
    let v := (RatFunc.X : RatFunc K)
    let h := (RatFunc.C P - v^2)/24
    let Y := h^2/v
    h^2/Y = v ∧ v^2+24*h = RatFunc.C P ∧
      v*(v^2+24*h)+12*h*v+216*Y = value P := by
  dsimp only
  have neq := const_sub_Xsq_ne P
  have hv := RatFunc.X_ne_zero (K := K)
  have hh : (RatFunc.C P - (RatFunc.X : RatFunc K)^2)/24 ≠ 0 := div_ne_zero neq (by norm_num)
  constructor
  · field_simp
  constructor
  · ring
  · unfold value numerator
    simp only [map_add,map_mul,map_neg,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C]
    push_cast
    rw [show RatFunc.C (8:K) = 8 from map_natCast _ 8,
      show RatFunc.C (6:K) = 6 from map_natCast _ 6,
      show RatFunc.C (3:K) = 3 from map_natCast _ 3]
    field_simp
    ring

#print axioms topSum
#print axioms stencilGrade_injective
#print axioms stencilGrade_product
#print axioms contraction_lowers
#print axioms imagePolynomial_injective
#print axioms outputPolynomial_injective
#print axioms tiedLayer_injective
#print axioms named_components
end
end RankTwoAudit.GradedLeading
