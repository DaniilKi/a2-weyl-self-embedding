-- Remaining actual source placements and the change of physical target chart.
import DescentCoveredPhysicalBatch
import DescentPhysicalOreBatch

-- DescentMissingSimpleSheets.lean SHA256 cd943dbbb607728ab7ecb84a1f51fa12ed9bb36fa618f533fe4936a5bcbcaafd

namespace CubicDescentAssembly
open CubicRamification Polynomial CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private theorem low_cubic_value (N D : Polynomial K) (dn : D≠0)
    (degree : max N.natDegree D.natDegree=3) (s t : Option K)
    (first : (pointFactor N D s).natDegree<3) (second : (pointFactor N D t).natDegree<3) : s=t := by
  classical
  have live : N.coeff 3≠0 ∨ D.coeff 3≠0 := by
    rcases le_total N.natDegree D.natDegree with low|high
    · rw [max_eq_right low] at degree
      exact Or.inr (by rw [←degree,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr dn)
    · rw [max_eq_left high] at degree
      have nn : N≠0 := by intro dead; rw [dead,natDegree_zero] at degree; omega
      exact Or.inl (by rw [←degree,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nn)
  let inf : Option K := if D.coeff 3=0 then none else some (N.coeff 3/D.coeff 3)
  have unique (w : Option K) (low : (pointFactor N D w).natDegree<3) : w=inf := by
    have top := coeff_eq_zero_of_natDegree_lt low
    cases w with
    | none => change D.coeff 3=0 at top; simp [inf,top]
    | some c =>
      change (N-C c*D).coeff 3=0 at top
      rw [coeff_sub,coeff_C_mul,sub_eq_zero] at top
      have d : D.coeff 3≠0 := by
        intro dead; exact (live.resolve_right (fun ne => ne dead)) (by simpa [dead] using top)
      simp [inf,d,(div_eq_iff d).mpr top]
  exact (unique s first).trans (unique t second).symm

/-- A full-degree cubic fibre with no marked endpoints has a simple
interior point as soon as all interior index-three points are excluded. -/
theorem other_cubic_fibre_simple (N D : Polynomial K) (dn : D≠0)
    (red : ∀ a : K, D.eval a=0 → N.eval a≠0) (degree : max N.natDegree D.natDegree=3)
    (missing w : Option K) (low : (pointFactor N D missing).natDegree<3) (other : w≠missing)
    (atZero : w≠fibreValue N D 0) (noTriple : ∀ a : K, a≠0 → fibreIndex N D a≠3) :
    ∃ a : K, a≠0 ∧ fibreValue N D a=w ∧ fibreIndex N D a=1 := by
  classical
  let F := pointFactor N D w
  have cap : F.natDegree≤3 := by
    cases w with
    | none => exact (le_max_right _ _).trans degree.le
    | some c => exact (natDegree_sub_le _ _).trans ((max_le_max_left _ (natDegree_C_mul_le _ _)).trans degree.le)
  have full : F.natDegree=3 := by
    by_contra dead; exact other (low_cubic_value N D dn degree w missing (by change F.natDegree<3; omega) low)
  have fn : F≠0 := by intro dead; simp [dead] at full
  by_contra bad
  have even (a : K) (ha : a∈F.roots.toFinset) : F.roots.count a=2 := by
    have root := (mem_roots fn).mp (Multiset.mem_toFinset.mp ha)
    obtain ⟨value,index⟩ := finite_fibre_index N D a w (red a) root
    have an : a≠0 := fun zero => atZero (zero ▸ value.symm)
    have pos := (rootMultiplicity_pos fn).mpr root
    have bound : F.rootMultiplicity a≤F.natDegree := by
      simpa using CubicDescentBounds.translated_roots_bound F {a} (F.rootMultiplicity a) (by simp)
    change fibreIndex N D a=F.rootMultiplicity a at index
    have one : fibreIndex N D a≠1 := fun e => bad ⟨a,an,value,e⟩
    have three := noTriple a an
    rw [count_roots]; omega
  have sum := Multiset.toFinset_sum_count_eq F.roots
  rw [Finset.sum_congr rfl even,Finset.sum_const,IsAlgClosed.card_roots_eq_natDegree,full] at sum
  change _*2=3 at sum
  omega

/-- For any regenerative physical cubic, every geometric target has a
simple physical sheet except possibly the unique missing fibre and the
image of t=0. A split missing fibre identifies those two values. -/
theorem regenerative_cubic_simple_sheets {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    max v.num.natDegree v.denom.natDegree=3 →
    generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q) →
    ∃ (t : Option BaseLine) (c : BaseLine) (i : ℕ), c≠0 ∧ i<3 ∧ pointFactor v.num v.denom t=C c*X^i ∧
      (∀ a : K, a≠0 → fibreValue N D a≠t.map ι) ∧
      (0 < i → fibreValue N D 0=t.map ι) ∧
      ∀ w : Option K, w≠t.map ι → w≠fibreValue N D 0 →
        ∃ a : K, a≠0 ∧ fibreValue N D a=w ∧ fibreIndex N D a=1 := by
  intro v ι N D degree eqn
  obtain ⟨⟨b,miss,_⟩,noTriple⟩ := regenerative_cubic_exceptional_fibre hr u h P Q unit degree eqn
  obtain ⟨t,c,i,tb,cn,bound,form⟩ := regenerative_missing_fibre ι u (twistedMomentum u h) P Q unit
    3 (by decide) degree eqn b miss
  have mapped : pointFactor N D (t.map ι)=C (ι c)*X^i := by
    have id : pointFactor N D (t.map ι)=(pointFactor v.num v.denom t).map ι := by
      cases t <;> simp [N,D,pointFactor,Polynomial.map_sub,Polynomial.map_mul,map_C]
    change pointFactor v.num v.denom t=C c*X^i at form
    rw [id,form]; simp
  have degree' : max N.natDegree D.natDegree=3 := by simpa only [N,D,natDegree_map_eq_of_injective ι.injective] using degree
  have dn : D≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr v.denom_ne_zero
  have cop : IsCoprime N D := v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)
  have red (a : K) (dz : D.eval a=0) : N.eval a≠0 := by
    intro nz; obtain ⟨f,g,id⟩ := cop; have h := congrArg (eval a) id; simp [nz,dz] at h
  have low : (pointFactor N D (t.map ι)).natDegree<3 := by
    rw [mapped,natDegree_C_mul ((map_ne_zero_iff ι ι.injective).mpr cn),natDegree_X_pow]; exact bound
  refine ⟨t,c,i,cn,bound,form,tb ▸ miss,fun pos => ?_,fun w different endpoint =>
    other_cubic_fibre_simple N D dn red degree' _ w low different endpoint noTriple⟩
  exact (finite_fibre_index N D 0 _ (red 0) (by simp [mapped,show i≠0 by omega])).1

/-- The remaining three placements use the original t=1/x chart. A pure
infinity fibre is triple, with two finite doubles. A split fibre has
indices (1,2) or (2,1) at zero and infinity and four doubles in total. -/
theorem regenerative_missing_profiles {r : K} (hr : Transcendental ℚ r)
    (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1) :
    let v := positionLineEquiv u
    let ι := baseValue r hr
    let N := v.num.map ι
    let D := v.denom.map ι
    max v.num.natDegree v.denom.natDegree=3 →
    generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q) →
    ∃ (b : Option BaseLine) (c : BaseLine) (i : ℕ), c≠0 ∧ pointFactor v.num v.denom b=C c*X^i ∧
      (∀ a : K, a≠0 → fibreValue N D a≠b.map ι) ∧
      ((i=0 ∧ infinityIndex N D=3 ∧ profileCount N D 2=2 ∧ profileCount N D 3=1) ∨
       ((i=1 ∧ fibreIndex N D 0=1 ∧ infinityIndex N D=2) ∨
        (i=2 ∧ fibreIndex N D 0=2 ∧ infinityIndex N D=1)) ∧
         profileCount N D 2=4 ∧ profileCount N D 3=0) := by
  classical
  intro v ι N D deg eqn
  obtain ⟨b,c,i,cn,cap,form,miss,_,_⟩ := regenerative_cubic_simple_sheets hr u h P Q unit deg eqn
  have noInterior := (regenerative_cubic_exceptional_fibre hr u h P Q unit deg eqn).2
  have mapped : pointFactor N D (b.map ι)=C (ι c)*X^i := by
    have id : pointFactor N D (b.map ι)=(pointFactor v.num v.denom b).map ι := by
      cases b <;> simp [N,D,pointFactor,Polynomial.map_sub,Polynomial.map_mul,map_C]
    change pointFactor v.num v.denom b=C c*X^i at form
    rw [id,form]; simp
  have deg' : max N.natDegree D.natDegree=3 := by simpa only [N,D,natDegree_map_eq_of_injective ι.injective] using deg
  have dn : D≠0 := (Polynomial.map_ne_zero_iff ι.injective).mpr v.denom_ne_zero
  have cop : IsCoprime N D := v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)
  have nc (s : K) : N-C s*D≠0 := by
    intro dead; have f := sub_eq_zero.mp dead
    have dd := natDegree_eq_zero_of_isUnit (cop.symm.isUnit_of_dvd ⟨C s,f.trans (mul_comm _ _)⟩)
    have bound := natDegree_C_mul_le s D; rw [←f,dd] at bound; omega
  have lc := (map_ne_zero_iff ι ι.injective).mpr cn
  have fd : (pointFactor N D (b.map ι)).natDegree=i := by rw [mapped,natDegree_C_mul lc,natDegree_X_pow]
  have inf := infinity_fibre_order N D dn nc (b.map ι)
  simp only [deg',fd] at inf
  have ix : infinityIndex N D=3-i := inf cap
  have allFinite (a : K) : fibreIndex N D a≠3 := by
    by_cases zero : a=0
    · subst a; intro tr
      have base := finite_index_base_change ι v.num v.denom 0
      rw [map_zero] at base
      exact totally_ramified_zero_no_regeneration u (twistedMomentum u h) 3 (by decide) P Q unit deg (base.symm.trans tr) eqn
    · exact noInterior a zero
  have count : profileCount N D 3=(if infinityIndex N D=3 then 1 else 0) := by
    simp [profileCount,allFinite]
  have prof := regenerative_cubic_profiles hr u h P Q unit deg eqn
  change (profileCount N D 2=4 ∧ profileCount N D 3=0) ∨ (profileCount N D 2=2 ∧ profileCount N D 3=1) at prof
  refine ⟨b,c,i,cn,form,miss,?_⟩
  by_cases z : i=0
  · have inf3 : infinityIndex N D=3 := by omega
    simp only [inf3,ite_true] at count
    exact Or.inl ⟨z,inf3,by omega,count⟩
  · have red (dead : D.eval 0=0) : N.eval 0≠0 := by
      intro nz; obtain ⟨f,g,id⟩ := cop; have h := congrArg (eval (0:K)) id; simp [dead,nz] at h
    have m := (finite_fibre_index N D 0 (b.map ι) red (by rw [mapped]; simp [z])).2
    have ord : (X^i : Polynomial K).rootMultiplicity 0=i := by
      simpa only [map_zero,sub_zero] using rootMultiplicity_X_sub_C_pow (0:K) i
    rw [mapped,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero i X_ne_zero)),rootMultiplicity_C,zero_add,ord] at m
    have ne : infinityIndex N D≠3 := by omega
    simp only [ite_eq_right ne] at count
    exact Or.inr ⟨by omega,by omega,count⟩

#print axioms regenerative_missing_profiles
#print axioms other_cubic_fibre_simple
#print axioms regenerative_cubic_simple_sheets
end
end CubicDescentAssembly

-- DescentOriginalTargetChange.lean SHA256 01fe00f8fae24c7c695d569e0306052e8ecfa084b882703880d3e5cdf88f405c

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicComponentBalance.Chart
noncomputable section
attribute [-instance] positionFieldComm

private theorem base_scalar_in_closure (c : BaseLine) :
    RatFunc.C c ∈ Subfield.closure ({RatFunc.C (RatFunc.X : BaseLine),0} : Set SourceLine) := by
  rw [target_line_field]
  exact (IntermediateField.adjoin BaseLine ({0} : Set SourceLine)).algebraMap_mem c

theorem base_scalar_in_generated (c : BaseLine) (a v : Ambient) :
    embedLine (RatFunc.C c) ∈ generatedOverParameter a v := by
  let S := (generatedOverParameter a v).comap embedLine
  have inc : Subfield.closure ({RatFunc.C (RatFunc.X : BaseLine),0}:Set SourceLine)≤S := by
    apply Subfield.closure_le.mpr
    rintro _ (rfl|rfl)
    · change embedLine (RatFunc.C (RatFunc.X : BaseLine)) ∈ generatedOverParameter a v
      rw [embedLine_base]; exact Subfield.subset_closure (by simp)
    · exact S.zero_mem
  exact inc (base_scalar_in_closure c)

theorem base_scalar_commutes_derivative (c : BaseLine) : Commute genericDerivative (embedLine (RatFunc.C c)) := by
  have all (f : SourceLine) (member : f ∈ Subfield.closure ({RatFunc.C (RatFunc.X : BaseLine),0}:Set SourceLine)) :
      Commute genericDerivative (embedLine f) := by
    induction member using Subfield.closure_induction with
    | mem f member =>
      rcases member with rfl|rfl
      · rw [embedLine_base]; apply sub_eq_zero.mp
        change positionDerivative (embedChart (coefficient (x*y)))=0
        rw [derivative_on_chart,tangent_parameter,smul_zero,map_zero,map_zero]
      · rw [map_zero]; exact Commute.zero_right _
    | one => rw [map_one]; exact Commute.one_right _
    | add _ _ _ _ ih jh => rw [map_add]; exact ih.add_right jh
    | mul _ _ _ _ ih jh => rw [map_mul]; exact ih.mul_right jh
    | neg _ _ ih => rw [map_neg]; exact ih.neg_right
    | inv _ _ ih => rw [map_inv₀]; exact ih.inv_right₀
  exact all _ (base_scalar_in_closure c)

def shiftPhysicalTarget (u : positionField) (c : BaseLine) : positionField := u-positionLineEquiv.symm (RatFunc.C c)

theorem shifted_target_derivative (u : positionField) (c : BaseLine) :
    positionDerivative (shiftPhysicalTarget u c)=positionDerivative u := by
  change positionDerivative (u.val-embedLine (RatFunc.C c))=positionDerivative u.val
  unfold positionDerivative
  rw [mul_sub,sub_mul,(base_scalar_commutes_derivative c).eq]
  abel

theorem shifted_generated_field (u h : positionField) (c : BaseLine) :
    generatedOverParameter (shiftPhysicalTarget u c) (twistedMomentum (shiftPhysicalTarget u c) h)=
      generatedOverParameter u (twistedMomentum u h) := by
  have momentum : twistedMomentum (shiftPhysicalTarget u c) h=twistedMomentum u h := by
    unfold twistedMomentum; rw [shifted_target_derivative]
  rw [momentum]
  let v := twistedMomentum u h
  let s := (shiftPhysicalTarget u c).val
  change generatedOverParameter s v=generatedOverParameter u.val v
  apply le_antisymm
  · apply Subfield.closure_le.mpr
    rintro _ (rfl|rfl|rfl)
    · exact Subfield.subset_closure (by simp)
    · exact Subfield.sub_mem _ (Subfield.subset_closure (by simp)) (base_scalar_in_generated c u.val v)
    · exact Subfield.subset_closure (by simp)
  · apply Subfield.closure_le.mpr
    rintro _ (rfl|rfl|rfl)
    · exact Subfield.subset_closure (by simp)
    · have pos : s ∈ generatedOverParameter s v := Subfield.subset_closure (by simp)
      have restore := Subfield.add_mem _ pos (base_scalar_in_generated c s v)
      change u.val-embedLine (RatFunc.C c)+embedLine (RatFunc.C c) ∈ _ at restore
      rwa [sub_add_cancel] at restore
    · exact Subfield.subset_closure (by simp)

/-- Send a specified base-rational missing target to infinity while
retaining the original physical source and rational scalar twist. -/
def missingTargetChart (u : positionField) : Option BaseLine → positionField
  | none => u
  | some c => (shiftPhysicalTarget u c)⁻¹

theorem missing_target_field (u h : positionField) (hn : positionDerivative u≠0) (b : Option BaseLine) :
    generatedOverParameter (missingTargetChart u b) (twistedMomentum (missingTargetChart u b) h)=
      generatedOverParameter u (twistedMomentum u h) := by
  cases b with
  | none => rfl
  | some c =>
    let s := shiftPhysicalTarget u c
    have sn : s.val≠0 := by
      intro z
      apply hn
      rw [←shifted_target_derivative u c]
      change positionDerivative s.val=0
      rw [z,positionDerivative,mul_zero,zero_mul,sub_self]
    exact (reciprocal_field s.property sn h.val).trans (shifted_generated_field u h c)

#print axioms base_scalar_in_generated
#print axioms base_scalar_commutes_derivative
#print axioms shifted_target_derivative
#print axioms shifted_generated_field
#print axioms missing_target_field
end
end CubicDescentAssembly
