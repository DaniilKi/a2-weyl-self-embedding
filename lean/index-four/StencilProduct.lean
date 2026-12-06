import ChartStencil
import GradedLeading
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Order.Monoid.Prod

/-! A full binomial product expansion for any two Laurent normal monomials,
including all lower terms. -/
namespace RankTwoAudit.StencilProduct
open RankTwo ChartStencil
open scoped Classical
noncomputable section

def powers (m n : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 n
def monomial (s : Index) (m n : ℕ) (c : ℂ) : Stencil :=
  Finsupp.single s (MvPolynomial.monomial (powers m n) c)
def bin (j u : ℕ) (a : ℤ) : ℂ := j.choose u * (-(a : ℂ))^(j-u)

theorem monomial_apply (s : Index) (m n : ℕ) (c : ℂ) (f : LaurentChart.V) (i k : ℤ) :
    realize (monomial s m n c) f i k =
      c * (i : ℂ)^m * (k : ℂ)^n * f (i-s.1) (k-s.2) := by
  simp [monomial,atom,atIndex,MvPolynomial.eval_monomial,powers,
    Finsupp.prod_add_index,pow_add,mul_assoc]

theorem translated_pow (x : ℂ) (a : ℤ) (j : ℕ) :
    (x-a)^j = ∑ u ∈ Finset.range (j+1), bin j u a * x^u := by
  rw [sub_eq_add_neg,add_pow]
  apply Finset.sum_congr rfl
  intro i _
  unfold bin
  ring

def product (s t : Index) (m n j l : ℕ) (c d : ℂ) : Stencil :=
  ∑ u ∈ Finset.range (j+1), ∑ v ∈ Finset.range (l+1),
    monomial (s+t) (m+u) (n+v) (c*d*bin j u s.1*bin l v s.2)

theorem product_correct (s t : Index) (m n j l : ℕ) (c d : ℂ) :
    realize (monomial s m n c) * realize (monomial t j l d) =
      realize (product s t m n j l c d) := by
  apply LinearMap.ext
  intro f
  funext i k
  simp only [product,Module.End.mul_apply,monomial_apply,map_sum,LinearMap.sum_apply,
    Finset.sum_apply,Int.cast_sub,Prod.fst_add,Prod.snd_add,sub_sub]
  rw [translated_pow,translated_pow]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [pow_add,pow_add]
  ring

abbrev Coeff := Exponents →₀ ℂ
def layers : Stencil →ₗ[ℂ] (Degree →₀ Coeff) :=
  (Finsupp.curryLinearEquiv ℂ).toLinearMap.comp ((Finsupp.lmapDomain ℂ ℂ gradeKey).comp flatten.toLinearMap)

def weight (s : Index) (m n : ℕ) : Degree := toLex ((m:ℤ),3*s.2+5*n)
def symbolExp (s : Index) (m n : ℕ) : Exponents := (s.1+m-3*n,s.2+n,(n:ℤ))

theorem layers_monomial (s : Index) (m n : ℕ) (c : ℂ) :
    layers (monomial s m n c) = Finsupp.single (weight s m n)
      (Finsupp.single (symbolExp s m n) c) := by
  have mon : (MvPolynomial.basisMonomials (Fin 2) ℂ).repr (MvPolynomial.monomial (powers m n) c) =
      Finsupp.single (powers m n) c := rfl
  have base : layers (monomial s m n c) = Finsupp.single (gradeKey (s,powers m n)).1
      (Finsupp.single (gradeKey (s,powers m n)).2 c) := by
    simp [layers,monomial,flatten,mon,Finsupp.lmapDomain_apply]
  rw [base]
  simp [gradeKey,powers,weight,symbolExp,Finsupp.single_apply]

theorem weight_add (s t : Index) (m n j l : ℕ) :
    weight (s+t) (m+j) (n+l) = weight s m n + weight t j l := by
  change toLex (((m+j:ℕ):ℤ),3*(s.2+t.2)+5*((n+l:ℕ):ℤ)) =
    toLex ((m:ℤ)+j,(3*s.2+5*n)+(3*t.2+5*l))
  apply toLex_inj.mpr
  simp
  omega

theorem exp_add (s t : Index) (m n j l : ℕ) :
    symbolExp (s+t) (m+j) (n+l) = symbolExp s m n + symbolExp t j l := by
  simp [symbolExp,Prod.mk_add_mk]
  omega

theorem lower_weight {s t : Index} {m n j l u v : ℕ} (hu : u ≤ j) (hv : v ≤ l)
    (lt : u ≠ j ∨ v ≠ l) :
    weight (s+t) (m+u) (n+v) < weight s m n + weight t j l := by
  rw [←weight_add]
  apply Prod.Lex.lt_iff.mpr
  dsimp [weight]
  omega

/-- Every layer at or above the expected top is exhausted by the ordinary
product of the uncontracted monomials. -/
theorem upper_layer (s t : Index) (m n j l : ℕ) (c d : ℂ) (g : Degree)
    (hg : weight s m n + weight t j l ≤ g) :
    layers (product s t m n j l c d) g =
      Finsupp.single (weight s m n + weight t j l)
        (Finsupp.single (symbolExp s m n + symbolExp t j l) (c*d)) g := by
  simp only [product,map_sum,Finsupp.finsetSum_apply,layers_monomial]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single l]
    · simp [bin,weight_add,exp_add]
    · intro v hv neq
      have low := lower_weight (s := s) (t := t) (m := m) (n := n)
        (j := j) (l := l) (u := j) (v := v) le_rfl (by simpa using hv) (Or.inr neq)
      exact Finsupp.single_eq_of_ne (ne_of_lt (lt_of_lt_of_le low hg)).symm
    · simp
  · intro u hu neq
    apply Finset.sum_eq_zero
    intro v hv
    have low := lower_weight (s := s) (t := t) (m := m) (n := n)
      (j := j) (l := l) (u := u) (v := v) (by simpa using hu) (by simpa using hv) (Or.inl neq)
    exact Finsupp.single_eq_of_ne (ne_of_lt (lt_of_lt_of_le low hg)).symm
  · simp

abbrev Laurent := AddMonoidAlgebra ℂ Exponents
def component (g : Degree) : Stencil →ₗ[ℂ] Laurent :=
  (AddMonoidAlgebra.coeffLinearEquiv ℂ).symm.toLinearMap.comp ((Finsupp.lapply g).comp layers)
abbrev wt (u : RawIndex) := weight u.1 (u.2 0) (u.2 1)
abbrev ex (u : RawIndex) := symbolExp u.1 (u.2 0) (u.2 1)
abbrev unitTerm (u : RawIndex) (c : ℂ) := monomial u.1 (u.2 0) (u.2 1) c
abbrev multTerm (u v : RawIndex) (c d : ℂ) :=
  product u.1 v.1 (u.2 0) (u.2 1) (v.2 0) (v.2 1) c d

private theorem powers_of (e : Fin 2 →₀ ℕ) : powers (e 0) (e 1) = e := by
  ext i
  fin_cases i <;> simp [powers,Finsupp.single_apply]

theorem reconstruct (w : Stencil) :
    ∑ u ∈ (flatten w).support, unitTerm u (flatten w u) = w := by
  classical
  have part (u : RawIndex) (c : ℂ) : flatten (unitTerm u c) = Finsupp.single u c := by
    have mon : (MvPolynomial.basisMonomials (Fin 2) ℂ).repr (MvPolynomial.monomial u.2 c) =
        Finsupp.single u.2 c := rfl
    simp [monomial,powers_of,flatten,mon]
  apply flatten.injective
  rw [map_sum]
  simp_rw [part]
  exact Finsupp.sum_single _

def compose (w v : Stencil) : Stencil :=
  ∑ u ∈ (flatten w).support, ∑ t ∈ (flatten v).support,
    multTerm u t (flatten w u) (flatten v t)

theorem compose_correct (w v : Stencil) : realize (compose w v) = realize w * realize v := by
  have calcW := congrArg realize (reconstruct w)
  have calcV := congrArg realize (reconstruct v)
  rw [map_sum] at calcW calcV
  rw [←calcW,←calcV]
  simp only [compose,map_sum,Finset.sum_mul,Finset.mul_sum,unitTerm,multTerm,product_correct]
  exact Finset.sum_comm

theorem normal_product (x y : W) : normal (x*y) = compose (normal x) (normal y) := by
  apply unique_coefficients
  rw [realize_normal,compose_correct,realize_normal,realize_normal,map_mul]

theorem component_term (g : Degree) (u : RawIndex) (c : ℂ) :
    component g (unitTerm u c) = if wt u=g then AddMonoidAlgebra.single (ex u) c else 0 := by
  change AddMonoidAlgebra.ofCoeff (layers _ g) = _
  rw [layers_monomial]
  by_cases h : wt u=g
  · simp [h,Finsupp.single_apply,wt] at *
  · simp [h,Finsupp.single_apply,wt] at *

theorem component_product (g : Degree) (u v : RawIndex) (c d : ℂ) (hg : wt u+wt v ≤ g) :
    component g (multTerm u v c d) =
      if wt u+wt v=g then AddMonoidAlgebra.single (ex u+ex v) (c*d) else 0 := by
  change AddMonoidAlgebra.ofCoeff (layers _ g) = _
  rw [upper_layer _ _ _ _ _ _ _ _ _ hg]
  by_cases h : wt u+wt v=g <;> simp [Finsupp.single_apply,h,wt] at *

theorem component_at_sum (w v : Stencil) (M N : Degree)
    (hw : ∀ u ∈ (flatten w).support, wt u ≤ M)
    (hv : ∀ t ∈ (flatten v).support, wt t ≤ N) :
    component (M+N) (compose w v) = component M w * component N v := by
  have left := congrArg (component M) (reconstruct w)
  have right := congrArg (component N) (reconstruct v)
  rw [map_sum] at left right
  rw [←left,←right]
  simp only [compose,map_sum,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro t ht
  rw [component_product _ _ _ _ _ (add_le_add (hw u hu) (hv t ht)),component_term,component_term]
  by_cases i : wt u=M
  · by_cases j : wt t=N
    · simp [i,j,AddMonoidAlgebra.single_mul_single]
    · have ne := ne_of_lt (add_lt_add_of_le_of_lt (hw u hu) (lt_of_le_of_ne (hv t ht) j))
      simp [ne,j]
  · have ne := ne_of_lt (add_lt_add_of_lt_of_le (lt_of_le_of_ne (hw u hu) i) (hv t ht))
    simp [ne,i]

theorem component_above_sum (w v : Stencil) (M N g : Degree)
    (hw : ∀ u ∈ (flatten w).support, wt u ≤ M)
    (hv : ∀ t ∈ (flatten v).support, wt t ≤ N) (hg : M+N < g) :
    component g (compose w v) = 0 := by
  simp only [compose,map_sum]
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro t ht
  have lt := lt_of_le_of_lt (add_le_add (hw u hu) (hv t ht)) hg
  rw [component_product _ _ _ _ _ lt.le,if_neg lt.ne]

def principal (w : Stencil) : Laurent := AddMonoidAlgebra.ofCoeff (GradedLeading.highest (layers w))

private theorem coeff_at_index (w : Stencil) (u : RawIndex) :
    (layers w (wt u)) (ex u) = flatten w u := by
  change Finsupp.mapDomain gradeKey (flatten w) (gradeKey u) = _
  exact Finsupp.mapDomain_apply_of_injective gradeKey_injective _ _

private theorem component_zero_iff (w : Stencil) (g : Degree) :
    component g w = 0 ↔ layers w g = 0 := by
  change AddMonoidAlgebra.ofCoeff (layers w g) = 0 ↔ _
  constructor
  · exact fun h => congrArg AddMonoidAlgebra.coeff h
  · intro h; rw [h]; rfl

private theorem principal_at (w : Stencil) (M : Degree) (hn : component M w ≠ 0)
    (bound : ∀ g, M < g → component g w = 0) : principal w = component M w := by
  apply congrArg AddMonoidAlgebra.ofCoeff
  apply GradedLeading.highest_at ((component_zero_iff w M).not.mp hn)
  intro g hg
  by_contra! hi
  exact hg ((component_zero_iff w g).mp (bound g hi))

theorem peak (w : Stencil) (hne : w ≠ 0) :
    ∃ M : Degree, (∀ u ∈ (flatten w).support, wt u ≤ M) ∧
      component M w ≠ 0 ∧ principal w = component M w := by
  classical
  have nonempty : (flatten w).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h =>
    hne (flatten.injective ((Finsupp.support_eq_empty.mp h).trans flatten.map_zero.symm)))
  obtain ⟨u,hu,le⟩ := Finset.exists_max_image (flatten w).support wt nonempty
  have nz : component (wt u) w ≠ 0 := by
    intro z
    have bad := congrArg (fun p : Coeff => p (ex u)) ((component_zero_iff _ _).mp z)
    rw [coeff_at_index] at bad
    exact Finsupp.mem_support_iff.mp hu bad
  refine ⟨wt u,le,nz,principal_at _ _ nz ?_⟩
  intro g hg
  have expr := congrArg (component g) (reconstruct w)
  rw [←expr,map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  rw [component_term,if_neg (ne_of_lt (lt_of_le_of_lt (le t ht) hg))]

theorem principal_product (x y : W) :
    principal (normal (x*y)) = principal (normal x) * principal (normal y) := by
  have n0 : normal 0 = 0 := normalAdd.map_zero
  have p0 : principal 0 = 0 := by simp [principal,GradedLeading.highest]
  by_cases hx : x=0
  · simp [hx,n0,p0]
  by_cases hy : y=0
  · simp [hy,n0,p0]
  obtain ⟨M,hm,hn,he⟩ := peak (normal x) (fun z => hx (normal_injective (z.trans n0.symm)))
  obtain ⟨N,km,kn,ke⟩ := peak (normal y) (fun z => hy (normal_injective (z.trans n0.symm)))
  have eq := component_at_sum _ _ M N hm km
  rw [normal_product,he,ke,←eq]
  apply principal_at
  · rw [eq]; exact mul_ne_zero hn kn
  · exact fun g hg => component_above_sum _ _ M N g hm km hg

def polynomialLead : W →*₀ Laurent where
  toFun x := principal (normal x)
  map_zero' := by change principal (normalAdd 0) = 0; simp [principal,GradedLeading.highest]
  map_mul' := principal_product
  map_one' := by
    have nz : normal 1 ≠ 0 := fun h => one_ne_zero (normal_injective (h.trans normalAdd.map_zero.symm))
    obtain ⟨M,_,hn,he⟩ := peak _ nz
    have id := principal_product (1 : W) 1
    rw [one_mul,he] at id
    exact he.trans (mul_left_cancel₀ hn (id.symm.trans (mul_one _).symm))

theorem homogeneous (w : Stencil) (g : Degree) (a : Exponents)
    (ha : a ∈ (component g w).coeff.support) :
    3*a.2.1+2*a.2.2 = (ofLex g).2 := by
  have nz := Finsupp.mem_support_iff.mp ha
  change Finsupp.mapDomain gradeKey (flatten w) (g,a) ≠ 0 at nz
  obtain ⟨⟨⟨u,b⟩,e⟩,_,eq⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr nz))
  have pair := eq
  change gradeKey ((u,b),e) = (g,a) at pair
  have ew := congrArg (fun i : Degree × Exponents => (ofLex i.1).2) pair
  have eb := congrArg (fun i : Degree × Exponents => i.2.2.1) pair
  have en := congrArg (fun i : Degree × Exponents => i.2.2.2) pair
  dsimp [gradeKey] at ew eb en
  omega

theorem coeff_layer (w : Stencil) (g : Degree) : (component g w).coeff = layers w g := rfl

theorem principal_nonzero (w : Stencil) (hn : w ≠ 0) : principal w ≠ 0 := by
  obtain ⟨_,_,ne,eq⟩ := peak w hn
  simpa [eq] using ne

#print axioms product_correct
#print axioms upper_layer
#print axioms normal_product
#print axioms component_at_sum
#print axioms component_above_sum
#print axioms polynomialLead
#print axioms homogeneous
end
end RankTwoAudit.StencilProduct
