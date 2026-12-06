import RankTwo
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad

/-! The Laurent chart of each physical Weyl polynomial admits a unique finite
normal form by shifts of r,y and ordinary polynomials in their Euler indices. -/
namespace RankTwoAudit.ChartStencil
open RankTwo RankTwo.LaurentChart MvPolynomial AlgebraicAnalysis AlgebraicAnalysis.Weyl
noncomputable section
open scoped Classical
abbrev Index := ℤ × ℤ
abbrev Poly := MvPolynomial (Fin 2) ℂ
abbrev Stencil := Index →₀ Poly

def atIndex (p : Poly) (i k : ℤ) : ℂ := eval ![(i : ℂ),(k : ℂ)] p
def atom (s : Index) : Poly →ₗ[ℂ] Op where
  toFun p :=
    { toFun := fun f i k => atIndex p i k * f (i-s.1) (k-s.2)
      map_add' := fun f g => by funext i k; exact mul_add _ _ _
      map_smul' := fun c f => by funext i k; dsimp; ring }
  map_add' p q := by ext f i k; simp [atIndex,add_mul]
  map_smul' c p := by ext f i k; simp [atIndex,Algebra.smul_def,mul_assoc]

def realize : Stencil →ₗ[ℂ] Op := Finsupp.lsum ℂ atom
@[simp] theorem single_realize (s : Index) (p : Poly) :
    realize (Finsupp.single s p) = atom s p := Finsupp.lsum_single _ _ _ _

def delta (i k : ℤ) : V := fun j l => if j=i ∧ l=k then 1 else 0

theorem coefficient (w : Stencil) (s : Index) (i k : ℤ) :
    realize w (delta (i-s.1) (k-s.2)) i k = atIndex (w s) i k := by
  induction w using Finsupp.induction_linear with
  | zero => simp [atIndex]
  | add u v hu hv =>
    simp only [map_add,LinearMap.add_apply,Pi.add_apply,Finsupp.add_apply,hu,hv]
    simp [atIndex]
  | single t p =>
    rw [single_realize]
    rcases s with ⟨a,b⟩
    rcases t with ⟨c,d⟩
    by_cases ha : c=a <;> by_cases hb : d=b <;>
      simp [atom,delta,ha,hb,Finsupp.single_apply,Prod.ext_iff,atIndex]

theorem unique_coefficients : Function.Injective realize := by
  intro u v eq
  ext1 s
  apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℤ => (n : ℂ)))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective)
  intro x hx
  obtain ⟨i,hi⟩ := hx 0 (Set.mem_univ _)
  obtain ⟨k,hk⟩ := hx 1 (Set.mem_univ _)
  have vec : x = ![(i : ℂ),(k : ℂ)] := by funext j; fin_cases j <;> simp [hi,hk]
  rw [vec]
  change atIndex (u s) i k = atIndex (v s) i k
  rw [←coefficient,←coefficient,eq]

def translate (s : Index) (p : Poly) : Poly :=
  bind₁ (fun j => MvPolynomial.X j - C (![(s.1 : ℂ),(s.2 : ℂ)] j)) p

theorem at_translate (s : Index) (p : Poly) (i k : ℤ) :
    atIndex (translate s p) i k = atIndex p (i-s.1) (k-s.2) := by
  unfold translate atIndex eval
  rw [eval₂Hom_bind₁]
  congr 2
  funext j
  fin_cases j <;> simp

theorem atom_mul (s t : Index) (p q : Poly) :
    atom s p * atom t q = atom (s+t) (p * translate s q) := by
  apply LinearMap.ext
  intro f
  funext i k
  change atIndex p i k * (atIndex q (i-s.1) (k-s.2) * _) = atIndex _ i k * _
  rw [show atIndex (p*translate s q) i k = atIndex p i k * atIndex (translate s q) i k from map_mul ..,
    at_translate,mul_assoc]
  simp [sub_sub]

def eulerMon (i k : ℕ) : Poly := MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ k

/-- Full uniform product law for two normal monomials. Expanding the two
translated powers gives the triangular binomial coefficients. -/
theorem basis_product (s t : Index) (i k j l : ℕ) :
    atom s (eulerMon i k) * atom t (eulerMon j l) =
      atom (s+t) (eulerMon i k * ((MvPolynomial.X 0 - C (s.1 : ℂ))^j *
        (MvPolynomial.X 1 - C (s.2 : ℂ))^l)) := by
  rw [atom_mul]
  simp [translate,eulerMon]

def present : Subalgebra ℂ Op where
  carrier := LinearMap.range realize
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  one_mem' := by
    refine ⟨Finsupp.single (0,0) 1,?_⟩
    rw [single_realize]
    ext f i k
    simp [atom,atIndex]
  mul_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,add_mul]; exact add_mem ha hb
    | single s p =>
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add,mul_add]; exact add_mem ha hb
      | single t q =>
        exact ⟨Finsupp.single (s+t) (p*translate s q),by simp [atom_mul]⟩
  algebraMap_mem' c := by
    refine ⟨Finsupp.single (0,0) (C c),?_⟩
    rw [single_realize,Algebra.algebraMap_eq_smul_one]
    ext f i k
    simp [atom,atIndex]

private theorem atom_mem (s : Index) (p : Poly) : atom s p ∈ present :=
  ⟨_,single_realize s p⟩
private theorem mon_mem (a b : ℤ) : mon a b ∈ present := by
  convert atom_mem (a,b) 1 using 1
  ext f i k
  simp [mon,atom,atIndex]
private theorem dr_mem : dr ∈ present := by
  convert atom_mem (-1,0) (MvPolynomial.X 0 + 1) using 1
  ext f i k
  simp [dr,atom,atIndex]
private theorem dy_mem : dy ∈ present := by
  convert atom_mem (0,-1) (MvPolynomial.X 1 + 1) using 1
  ext f i k
  simp [dy,atom,atIndex]

private theorem generator_mem (j : Fin 2 ⊕ Fin 2) : chart (gen j) ∈ present := by
  have pr : primitive ∈ present := by
    unfold primitive
    exact present.sub_mem (present.add_mem (present.sub_mem (mon_mem ..)
      (present.smul_mem (mon_mem ..) _)) (present.smul_mem (mon_mem ..) _)) (present.smul_mem (mon_mem ..) _)
  have po : potential ∈ present := by
    unfold potential
    exact present.sub_mem (present.add_mem (present.sub_mem present.one_mem
      (present.smul_mem (mon_mem ..) _)) (present.smul_mem (mon_mem ..) _)) (present.smul_mem (mon_mem ..) _)
  have gr : gaugedDr ∈ present := present.add_mem dr_mem (present.smul_mem (present.mul_mem (mon_mem ..) pr) _)
  have gy : gaugedDy ∈ present := present.sub_mem dy_mem (present.mul_mem (mon_mem ..) po)
  rcases j with j|j <;> fin_cases j
  all_goals first | change chart posX ∈ present | change chart posQ ∈ present |
    change chart momP ∈ present | change chart momZ ∈ present
  all_goals simp only [chart_x,chart_q,chart_p,chart_z,LaurentChart.X,Q,P,Z]
  all_goals solve_by_elim (maxDepth := 20) only [mon_mem,gr,gy,
    present.one_mem,present.smul_mem,present.mul_mem,present.add_mem,present.sub_mem]

theorem chart_mem (w : W) : chart w ∈ present := by
  let proj := RingQuot.mkAlgHom ℂ (freeWeylRelation (Matrix.J (Fin 2) ℂ))
  obtain ⟨q,rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (freeWeylRelation (Matrix.J (Fin 2) ℂ)) w
  change chart (proj q) ∈ present
  induction q using FreeAlgebra.induction ℂ (Fin 2 ⊕ Fin 2) with
  | grade0 c => rw [proj.commutes,chart.commutes]; exact present.algebraMap_mem _
  | grade1 j => exact generator_mem j
  | mul a b ha hb => simpa only [map_mul] using present.mul_mem ha hb
  | add a b ha hb => simpa only [map_add] using present.add_mem ha hb

def normal (w : W) : Stencil := (chart_mem w).choose
theorem realize_normal (w : W) : realize (normal w) = chart w := (chart_mem w).choose_spec
def normalAdd : W →+ Stencil where
  toFun := normal
  map_zero' := unique_coefficients (by simp [realize_normal])
  map_add' x y := unique_coefficients (by simp [realize_normal])
theorem normal_injective : Function.Injective normal := fun u v eq =>
  faithful ((realize_normal u).symm.trans ((congrArg realize eq).trans (realize_normal v)))

abbrev Degree := ℤ ×ₗ ℤ
abbrev Exponents := ℤ × ℤ × ℤ
abbrev RawIndex := Index × (Fin 2 →₀ ℕ)

def flatten : Stencil ≃ₗ[ℂ] RawIndex →₀ ℂ :=
  (Finsupp.mapRange.linearEquiv (MvPolynomial.basisMonomials (Fin 2) ℂ).repr).trans
    (Finsupp.curryLinearEquiv ℂ).symm

def gradeKey : RawIndex → Degree × Exponents := fun ((a,b),e) =>
  let m : ℤ := e 0
  let n : ℤ := e 1
  (toLex (m,3*b+5*n),a+m-3*n,b+n,n)

theorem gradeKey_injective : Function.Injective gradeKey := by
  rintro ⟨⟨a,b⟩,e⟩ ⟨⟨c,d⟩,f⟩ eq
  have h₀ := congrArg (fun t : Degree × Exponents => (ofLex t.1).1) eq
  have h₁ := congrArg (fun t : Degree × Exponents => t.2.1) eq
  have h₂ := congrArg (fun t : Degree × Exponents => t.2.2.1) eq
  have h₃ := congrArg (fun t : Degree × Exponents => t.2.2.2) eq
  dsimp [gradeKey] at h₀ h₁ h₂ h₃
  have he : e=f := by
    ext i
    fin_cases i
    · change e 0 = f 0
      omega
    · change e 1 = f 1
      omega
  have ha : a=c := by omega
  have hb : b=d := by omega
  simp [he,ha,hb]

/-- Additive coefficient collection on the original W. Each layer is a
finite Laurent polynomial in r,Y,h, stored by its exponent triple. -/
def expansion : W →+ (Degree →₀ (Exponents →₀ ℂ)) :=
  (Finsupp.curryLinearEquiv ℂ).toLinearMap.toAddMonoidHom.comp
    ((Finsupp.lmapDomain ℂ ℂ gradeKey).toAddMonoidHom.comp
      (flatten.toLinearMap.toAddMonoidHom.comp normalAdd))

theorem expansion_injective : Function.Injective expansion := by
  exact (Finsupp.curryLinearEquiv ℂ).injective.comp
    ((Finsupp.mapDomain_injective gradeKey_injective).comp (flatten.injective.comp normal_injective))

#print axioms normal_injective
#print axioms basis_product
#print axioms expansion_injective
end
end RankTwoAudit.ChartStencil
