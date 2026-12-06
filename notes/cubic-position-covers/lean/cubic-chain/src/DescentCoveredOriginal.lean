import DescentSplitBatch

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicRamification
open CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm
variable {k K : Type*} [Field k] [Field K] [CharZero k] [CharZero K]

theorem original_two_fibres_span (N D : Polynomial k) (s t : Option k) (ne : s≠t) (w : Option k) :
    ∃ p q : k, pointFactor N D w=C p*pointFactor N D s+C q*pointFactor N D t := by
  cases s with
  | none =>
    cases t with
    | none => exact (ne rfl).elim
    | some b =>
      cases w with
      | none => exact ⟨1,0,by simp⟩
      | some c =>
        exact ⟨b-c,1,by simp only [pointFactor,map_sub,map_one,one_mul]; ring⟩
  | some a =>
    cases t with
    | none =>
      cases w with
      | none => exact ⟨0,1,by simp⟩
      | some c => exact ⟨1,a-c,by simp only [pointFactor,map_sub,map_one,one_mul]; ring⟩
    | some b =>
      have ab : a-b≠0 := sub_ne_zero.mpr (fun e => ne (congrArg some e))
      have combine (p q : k) : C p*(N-C a*D)+C q*(N-C b*D)=C (p+q)*N-C (p*a+q*b)*D := by
        simp only [map_add,map_mul]
        ring
      cases w with
      | none =>
        let p := -(a-b)⁻¹
        have coeff : p*a+(-p)*b = -1 := by dsimp [p]; field_simp; ring
        refine ⟨p,-p,?_⟩
        change D=C p*(N-C a*D)+C (-p)*(N-C b*D)
        rw [combine,coeff]; simp
      | some c =>
        let p := (c-b)/(a-b)
        let q := 1-p
        have sum : p+q=1 := by dsimp [q]; ring
        have coeff : p*a+q*b=c := by dsimp [q,p]; field_simp; ring
        refine ⟨p,q,?_⟩
        change N-C c*D=C p*(N-C a*D)+C q*(N-C b*D)
        rw [combine,sum,coeff,map_one,one_mul]

private theorem linear_fibre_shape (G : Polynomial k) (degree : G.natDegree=1) :
    ∃ l b : k, l≠0 ∧ G=C l*(X-C b) := by
  obtain ⟨l,ln,c,rep⟩ := natDegree_eq_one.mp degree
  refine ⟨l,-(c/l),ln,?_⟩
  have id : l*(c/l)=c := by field_simp
  rw [← rep,map_neg,sub_neg_eq_add,mul_add,← map_mul,id]

private theorem double_infinity_fibre (N D : Polynomial k)
    (degree : max N.natDegree D.natDegree=3) (inf : infinityIndex N D=2) :
    ∃ t : Option k, (pointFactor N D t).natDegree=1 := by
  unfold infinityIndex at inf
  split at inf
  · exact ⟨some 0,by simp [pointFactor]; omega⟩
  · split at inf
    · exact ⟨none,by change D.natDegree=1; omega⟩
    · exact ⟨some (N.leadingCoeff/D.leadingCoeff),by change (N-C _*D).natDegree=1; omega⟩

theorem point_factor_coefficients (w : Option k) (N D : Polynomial k) :
    ∃ a b : k, C a*N+C b*D=pointFactor N D w := by
  cases w with
  | none => exact ⟨0,1,by simp [pointFactor]⟩
  | some w => exact ⟨1,-w,by simp [pointFactor,sub_eq_add_neg]⟩

/-- Starting from the actual two marked double indices and one geometric
finite triple, the covered noncyclic model supplies its forced normalized
observable in the original target, including rationality of the triple. -/
theorem original_double_marks_triple_observable (ι : k →+* K) (v : RatFunc k)
    (degree : max v.num.natDegree v.denom.natDegree=3)
    (zero : fibreIndex v.num v.denom 0=2) (inf : infinityIndex v.num v.denom=2)
    (z : K) (zn : z≠0) (triple : fibreIndex (v.num.map ι) (v.denom.map ι) z=3) :
    ∃ B : k, B≠0 ∧ z=3*ι B ∧
      (RatFunc.X/RatFunc.C B)^2*((RatFunc.X/RatFunc.C B)-9)/((RatFunc.X/RatFunc.C B)-1) ∈ positionSpan v := by
  let s := fibreValue v.num v.denom 0
  let Z := pointFactor v.num v.denom s
  have ix : Z.rootMultiplicity 0=2 := by
    by_cases pole : v.denom.eval 0=0 <;> simpa [Z,s,fibreIndex,fibreValue,pointFactor,pole] using zero
  have nz : Z≠0 := by intro dead; simp [dead] at ix
  obtain ⟨G,fac,_⟩ := Z.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nz 0
  rw [ix,map_zero,sub_zero] at fac
  have gn : G≠0 := fun dead => nz (fac.trans (by simp [dead]))
  obtain ⟨t,tw⟩ := double_infinity_fibre v.num v.denom degree inf
  let W := pointFactor v.num v.denom t
  obtain ⟨m,B,mn,wform⟩ := linear_fibre_shape W tw
  have dg := congrArg natDegree fac
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) gn,natDegree_X_pow] at dg
  have ne : s≠t := by
    intro eqn
    have same : Z.natDegree=1 := by change (pointFactor _ _ s).natDegree=1; rw [eqn]; exact tw
    omega
  have cap (w : Option k) : (pointFactor v.num v.denom w).natDegree≤3 := by
    cases w with
    | none => exact (le_max_right _ _).trans_eq degree
    | some w => exact (natDegree_sub_le _ _).trans ((max_le_max_left _ (natDegree_C_mul_le w _)).trans_eq degree)
  have zd : Z.natDegree=3 := by
    have zc := cap s
    by_contra neq
    change Z.natDegree≤3 at zc
    exact ne (low_degree_fibre_unique v 3 (by decide) degree s t (show Z.natDegree<3 by omega) (by omega))
  obtain ⟨l,A,ln,gform⟩ := linear_fibre_shape G (by omega)
  have zform : Z=C l*(X^2*(X-C A)) := by rw [fac,gform]; ring
  let N := v.num.map ι
  let D := v.denom.map ι
  have mapped (w : Option k) :
      pointFactor N D (w.map ι)=(pointFactor v.num v.denom w).map ι := by
    cases w <;> simp [pointFactor,N,D]
  have ne' : s.map ι≠t.map ι := by
    intro same
    apply ne
    cases s <;> cases t <;> simp_all [ι.injective.eq_iff]
  let w := fibreValue N D z
  obtain ⟨p,q,pair⟩ := original_two_fibres_span N D (s.map ι) (t.map ι) ne' w
  have dgK : max N.natDegree D.natDegree≤3 := by simpa [N,D,natDegree_map_eq_of_injective ι.injective] using degree.le
  have geo : ∃ f : K, f≠0 ∧ pointFactor N D w=C f*(X-C z)^3 := by
    change fibreIndex N D z=3 at triple
    by_cases pole : D.eval z=0
    · simpa only [w,fibreValue,ite_eq_left pole,pointFactor] using full_triple_fibre D z
        ((le_max_right _ _).trans dgK) (by simpa only [N,D,fibreIndex,ite_eq_left pole] using triple)
    · let b := N.eval z/D.eval z
      have capK := (natDegree_sub_le N (C b*D)).trans ((max_le_max_left _ (natDegree_C_mul_le b D)).trans dgK)
      simpa only [w,fibreValue,ite_eq_right pole,pointFactor,b] using full_triple_fibre _ z capK
        (by simpa only [fibreIndex,b,ite_eq_right pole] using triple)
  obtain ⟨f,fn,hf⟩ := geo
  rw [pair,mapped,mapped] at hf
  change C p*Z.map ι+C q*W.map ι=C f*(X-C z)^3 at hf
  rw [zform,wform] at hf
  have cub := covered_triple_companions ι A B (p*ι l) (q*ι m) f z fn zn
    (by simpa only [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_C,map_X,map_mul,mul_assoc] using hf)
  have bn : B≠0 := fun dead => zn (by rw [cub.2,dead,map_zero,mul_zero])
  obtain ⟨a,b,first⟩ := point_factor_coefficients s v.num v.denom
  obtain ⟨c,d,last⟩ := point_factor_coefficients t v.num v.denom
  refine ⟨B,bn,cub.2,covered_triple_observable_mem v a b c d l m B ln mn bn ?_ (last.trans wform)⟩
  exact first.trans (cub.1 ▸ zform)

#print axioms original_double_marks_triple_observable
#print axioms original_two_fibres_span
#print axioms point_factor_coefficients
end
end CubicDescentAssembly
