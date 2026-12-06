import ChartStencil
import GradedLeading

/-! The maximal-sum rule on the actual physical polynomial Weyl algebra.
A coefficient is stored as a finite Laurent polynomial in r,Y,h. -/
namespace RankTwoAudit.PhysicalSymbol
open RankTwo ChartStencil GradedLeading
noncomputable section
open scoped Classical

abbrev Coefficient := Exponents →₀ ℂ
def lead (w : W) : Coefficient := highest (expansion w)

theorem regular (w : W) (hw : w ≠ 0) : lead w ≠ 0 := by
  apply highest_ne_zero
  intro eq
  exact hw (expansion_injective (eq.trans expansion.map_zero.symm))

theorem four_term_rule (x : Fin 4 → W) (hx : ∃ i, x i ≠ 0) :
    ∃ I : Finset (Fin 4), I.Nonempty ∧ (∀ i ∈ I, x i ≠ 0) ∧
    ((∑ i ∈ I, lead (x i)) ≠ 0 → lead (∑ i, x i) = ∑ i ∈ I, lead (x i)) :=
  topSum expansion expansion_injective x hx

def collect : Stencil →ₗ[ℂ] (Degree →₀ Coefficient) :=
  (Finsupp.curryLinearEquiv ℂ).toLinearMap.comp
    ((Finsupp.lmapDomain ℂ ℂ gradeKey).comp flatten.toLinearMap)

theorem collect_normal (w : W) : collect (normal w) = expansion w := rfl

theorem collect_single (s : Index) (e : Fin 2 →₀ ℕ) (c : ℂ) :
    collect (Finsupp.single s (MvPolynomial.monomial e c)) =
    Finsupp.single (gradeKey (s,e)).1 (Finsupp.single (gradeKey (s,e)).2 c) := by
  have mon : (MvPolynomial.basisMonomials (Fin 2) ℂ).repr (MvPolynomial.monomial e c) =
      Finsupp.single e c := rfl
  simp [collect,flatten,mon,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]

def slot (a b : ℤ) (n : ℕ) (c : ℂ) : Stencil :=
  Finsupp.single (a,b) (MvPolynomial.monomial (Finsupp.single 1 n) c)

theorem slot_action (a b : ℤ) (n : ℕ) (c : ℂ) (f : LaurentChart.V) (i k : ℤ) :
    realize (slot a b n c) f i k = c*(k : ℂ)^n * f (i-a) (k-b) := by
  simp [slot,atom,atIndex,MvPolynomial.eval_monomial]

theorem slot_collect (a b : ℤ) (n : ℕ) (c : ℂ) :
    collect (slot a b n c) =
    Finsupp.single (toLex (0,3*b+5*n)) (Finsupp.single (a-3*n,b+n,(n:ℤ)) c) := by
  simp [slot,collect_single,gradeKey,Finsupp.single_apply]

def zStencil := slot 6 (-3) 2 1 + slot 6 (-3) 1 4 + slot 6 (-3) 0 (15/4) -
    slot 0 (-1) 0 1

theorem z_normal : normal LaurentChart.Zw = zStencil := by
  apply unique_coefficients
  rw [realize_normal]
  apply LinearMap.ext
  intro f
  funext i k
  simp only [LaurentChart.chart_Zw,LaurentFibre.Z,zStencil,map_add,map_sub,
    LinearMap.add_apply,LinearMap.sub_apply,Pi.add_apply,Pi.sub_apply,slot_action]
  norm_num
  ring

theorem z_leading : lead LaurentChart.Zw = Finsupp.single (0,-1,2) 1 := by
  let g (n : ℤ) : Degree := toLex (0,n)
  let v : Coefficient := Finsupp.single (0,-1,2) 1
  have expand : expansion LaurentChart.Zw = Finsupp.single (g 1) v +
      Finsupp.single (g (-4)) (Finsupp.single (3,-2,1) 4) +
      Finsupp.single (g (-9)) (Finsupp.single (6,-3,0) (15/4)) -
      Finsupp.single (g (-3)) (Finsupp.single (0,-1,0) 1) := by
    rw [←collect_normal,z_normal,zStencil,map_sub,map_add,map_add]
    norm_num [slot_collect,g,v]
  have atTop : expansion LaurentChart.Zw (g 1) = v := by
    rw [expand]
    simp [Finsupp.single_apply,g]
  have vn : v ≠ 0 := by simp [v]
  have bound (d : Degree) (hd : expansion LaurentChart.Zw d ≠ 0) : d ≤ g 1 := by
    by_contra! h
    have other (n : ℤ) (hn : g n ≤ g 1) : g n ≠ d := ne_of_lt (lt_of_le_of_lt hn h)
    rw [expand] at hd
    simp [Finsupp.single_apply,other 1 le_rfl,other (-4) (by decide),
      other (-9) (by decide),other (-3) (by decide)] at hd
  exact (highest_at (atTop ▸ vn) bound).trans atTop

#print axioms four_term_rule
#print axioms regular
#print axioms collect_single
#print axioms z_leading
end
end RankTwoAudit.PhysicalSymbol
