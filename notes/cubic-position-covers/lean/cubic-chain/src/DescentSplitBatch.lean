-- Generated from the split-triple and row dimension sources by pack_cyclic.py split.
import DescentGeometricProfiles
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
import DescentAdditionalBatch

-- DescentSplitTriple.lean SHA256 66ba63b6920ce4107b339d291b34a4134fcc9cfa94a4a85610b26bc123c1359d

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicRamification
open CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm
variable {k K : Type*} [Field k] [Field K] [CharZero k] [CharZero K]

/-- A base monomial of degree one or two and a geometric translated cube
in one rational pencil determine the cube centre over the original base. -/
theorem split_pencil_centre (ι : k →+* K) (G : Polynomial k) (i : ℕ) (shape : i=1 ∨ i=2)
    (p q l z : K) (ln : l≠0) (zn : z≠0)
    (triple : C p*G.map ι + C q*X^i = C l*(X-C z)^3) : ∃ s : k, ι s=z := by
  have expand : C l*(X-C z)^3=C l*X^3+C (-3*l*z)*X^2+C (3*l*z^2)*X+C (-l*z^3) := by
    simp only [map_mul,map_neg,map_pow,map_ofNat]
    ring
  rw [expand] at triple
  have get (j : ℕ) := congrArg (fun F : Polynomial K => F.coeff j) triple
  have h0 := get 0
  have h1 := get 1
  have h2 := get 2
  have h3 := get 3
  rcases shape with e|e <;> subst i <;>
    simp only [coeff_add,coeff_C_mul,coeff_map,coeff_X_pow,coeff_C,coeff_X] at h0 h1 h2 h3 <;>
    norm_num at h0 h1 h2 h3
  · have fn := mul_ne_zero_iff.mp (show p*ι (G.coeff 3)≠0 from fun dead => ln (h3.symm.trans dead))
    refine ⟨-(G.coeff 2)/(3*G.coeff 3),?_⟩
    rw [map_div₀ ι,map_neg ι,map_mul ι,map_ofNat ι 3]
    apply (div_eq_iff (mul_ne_zero (by norm_num) fn.2)).mpr
    apply mul_left_cancel₀ fn.1
    linear_combination -h2-3*z*h3
  · have fn := mul_ne_zero_iff.mp (show p*ι (G.coeff 3)≠0 from fun dead => ln (h3.symm.trans dead))
    have vn : (3 : K)*l*z^2≠0 := mul_ne_zero (mul_ne_zero (by norm_num) ln) (pow_ne_zero _ zn)
    have nn := (mul_ne_zero_iff.mp (show p*ι (G.coeff 1)≠0 from fun dead => vn (h1.symm.trans dead))).2
    refine ⟨-3*G.coeff 0/G.coeff 1,?_⟩
    rw [map_div₀ ι,map_mul ι,map_neg ι,map_ofNat ι 3]
    apply (div_eq_iff nn).mpr
    apply mul_left_cancel₀ fn.1
    linear_combination -3*h0-z*h1

private theorem actual_triple (N D : Polynomial k) (degree : max N.natDegree D.natDegree≤3)
    (s : k) (index : fibreIndex N D s=3) :
    ∃ l : k, l≠0 ∧ pointFactor N D (fibreValue N D s)=C l*(X-C s)^3 := by
  by_cases pole : D.eval s=0
  · simpa only [fibreValue,ite_eq_left pole,pointFactor] using
      full_triple_fibre D s ((le_max_right _ _).trans degree)
        (by simpa only [fibreIndex,ite_eq_left pole] using index)
  · let y := N.eval s/D.eval s
    have cap := (natDegree_sub_le N (C y*D)).trans ((max_le_max_left _ (natDegree_C_mul_le y D)).trans degree)
    simpa only [fibreValue,ite_eq_right pole,pointFactor,y] using
      full_triple_fibre (N-C y*D) s cap (by simpa only [fibreIndex,ite_eq_right pole,y] using index)

private theorem projective_ratio_mem (v : RatFunc k) (s t : Option k) :
    let A := algebraMap (Polynomial k) (RatFunc k)
    A (pointFactor v.num v.denom s)/A (pointFactor v.num v.denom t) ∈ positionSpan v := by
  intro A
  have atMark (w : Option k) : ∃ a b : k, C a*v.num+C b*v.denom=pointFactor v.num v.denom w := by
    cases w with
    | none => exact ⟨0,1,by simp [pointFactor]⟩
    | some w => exact ⟨1,-w,by simp [pointFactor,sub_eq_add_neg]⟩
  obtain ⟨a,b,first⟩ := atMark s
  obtain ⟨c,d,last⟩ := atMark t
  rw [← first,← last]
  exact pencil_ratio_mem v a b c d

/-- The source coordinates are kept fixed. A split missing fibre and a
geometric triple in the actual map give the normalized Laurent observable
in the original target field. -/
theorem original_split_triple_observable (ι : k →+* K) (v : RatFunc k)
    (degree : max v.num.natDegree v.denom.natDegree=3)
    (t : Option k) (c : k) (cn : c≠0) (i : ℕ) (shape : i=1 ∨ i=2)
    (missing : pointFactor v.num v.denom t=C c*X^i)
    (z : K) (zn : z≠0) (index : fibreIndex (v.num.map ι) (v.denom.map ι) z=3) :
    ∃ s : k, s≠0 ∧ ι s=z ∧
      (RatFunc.X/RatFunc.C s-1)^3/(RatFunc.X/RatFunc.C s)^i ∈ positionSpan v := by
  let N := v.num.map ι
  let D := v.denom.map ι
  have dg : max N.natDegree D.natDegree≤3 := by
    simpa only [N,D,natDegree_map_eq_of_injective ι.injective] using degree.le
  obtain ⟨l,ln,triple⟩ := actual_triple N D dg z index
  have combo (u : Option K) : ∃ a b : K, pointFactor N D u=C a*N+C b*D := by
    cases u with
    | none => exact ⟨0,1,by simp [pointFactor]⟩
    | some w => exact ⟨1,-w,by simp [pointFactor,sub_eq_add_neg]⟩
  obtain ⟨p,q,pair⟩ := combo (fibreValue N D z)
  rw [pair] at triple
  obtain ⟨s,sz⟩ : ∃ s : k, ι s=z := by
    cases t with
    | none =>
      change v.denom=C c*X^i at missing
      have de : D=C (ι c)*X^i := by simp [D,missing]
      apply split_pencil_centre ι v.num i shape p (q*ι c) l z ln zn
      rw [de] at triple
      simpa only [map_mul,mul_assoc,N] using triple
    | some w =>
      change v.num-C w*v.denom=C c*X^i at missing
      have e := sub_eq_iff_eq_add.mp missing
      have ne : N=C (ι c)*X^i+C (ι w)*D := by simp [N,D,e]
      apply split_pencil_centre ι v.denom i shape (p*ι w+q) (p*ι c) l z ln zn
      change C (p*ι w+q)*D+C (p*ι c)*X^i=_
      rw [ne] at triple
      simp only [map_add,map_mul]
      linear_combination triple
  have sn : s≠0 := fun dead => zn (sz.symm.trans (dead ▸ map_zero ι))
  have ei := finite_index_base_change ι v.num v.denom s
  rw [sz,index] at ei
  obtain ⟨m,mn,h⟩ := actual_triple v.num v.denom degree.le s ei.symm
  have ratio := projective_ratio_mem v (fibreValue v.num v.denom s) t
  dsimp only at ratio
  rw [h,missing,map_mul,map_mul,map_pow,map_pow,map_sub,RatFunc.algebraMap_X,
    RatFunc.algebraMap_C,RatFunc.algebraMap_C,RatFunc.algebraMap_C] at ratio
  let S := positionSpan v
  have member := S.div_mem (S.mul_mem ratio (S.mul_mem (S.algebraMap_mem c) (S.pow_mem (S.algebraMap_mem s) i)))
    (S.mul_mem (S.algebraMap_mem m) (S.pow_mem (S.algebraMap_mem s) 3))
  have sn' := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr sn
  have mn' := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr mn
  have cn' := (map_ne_zero_iff RatFunc.C RatFunc.C_injective).mpr cn
  have xn : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  refine ⟨s,sn,sz,?_⟩
  change RatFunc.C m*(RatFunc.X-RatFunc.C s)^3/(RatFunc.C c*RatFunc.X^i)*
    (RatFunc.C c*RatFunc.C s^i)/(RatFunc.C m*RatFunc.C s^3) ∈ S at member
  convert member using 1
  rcases shape with e|e <;> subst i <;> field_simp <;> ring

#print axioms split_pencil_centre
#print axioms original_split_triple_observable
end
end CubicDescentAssembly

-- DescentRowDimension.lean SHA256 3ce59bbebb23aa2509a30168069fdf7ad8a42eb7875c388acaa4b5b80a19a0c8

namespace CubicDescentAssembly
noncomputable section
universe u v w
variable {k : Type u} [Field k] {W : Type w} [AddCommGroup W] [Module k W]

/-- A finite span of rows supported in orders below n has dimension at most
n if its coefficients distinguish rows and every leading coefficient lies
on one scalar line for its order. The scalar line may vary with the order. -/
theorem one_line_per_order (n : ℕ) (V : Type v) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (coeff : ℕ → V →ₗ[k] W)
    (faithful : ∀ y : V, (∀ i, coeff i y=0) → y=0)
    (support : ∀ y : V, ∀ i, n ≤ i → coeff i y=0)
    (line : ∀ j, ∃ a : W, ∀ y : V, (∀ i, j < i → coeff i y=0) →
      coeff j y ∈ Submodule.span k {a}) : Module.finrank k V ≤ n := by
  induction n generalizing V with
  | zero =>
    letI : Subsingleton V := ⟨fun a b => sub_eq_zero.mp
      (faithful (a-b) (fun i => support _ i (Nat.zero_le i)))⟩
    exact (Module.finrank_zero_of_subsingleton (R := k) (M := V)).le
  | succ n ih =>
    let f := coeff n
    obtain ⟨a,ha⟩ := line n
    have inc : LinearMap.range f ≤ Submodule.span k {a} := by
      rintro _ ⟨y,rfl⟩
      exact ha y (fun i gt => support y i gt)
    have rangeDim : Module.finrank k (LinearMap.range f) ≤ 1 :=
      (Submodule.finrank_mono inc).trans (finrank_span_le_card ({a} : Set W))
    let ker := LinearMap.ker f
    let rest (i : ℕ) := (coeff i).comp ker.subtype
    have kz : ∀ y : ker, (∀ i, rest i y=0) → y=0 := by
      intro y z
      exact Subtype.ext (faithful y.val (fun i => z i))
    have ks (y : ker) (i : ℕ) (hi : n ≤ i) : rest i y=0 := by
      rcases hi.eq_or_lt with e|lt
      · subst i
        exact y.property
      · exact support y.val i lt
    have kl (j : ℕ) : ∃ b : W, ∀ y : ker, (∀ i, j < i → rest i y=0) →
        rest j y ∈ Submodule.span k {b} := by
      obtain ⟨b,hb⟩ := line j
      exact ⟨b,fun y h => hb y.val h⟩
    have kerDim := ih ker rest kz ks kl
    have equal := LinearMap.finrank_range_add_finrank_ker f
    change Module.finrank k (LinearMap.range f)+Module.finrank k ker=Module.finrank k V at equal
    omega

#print axioms one_line_per_order
end
end CubicDescentAssembly

-- DescentMissingAlternatives.lean SHA256 277d6d6108956be11ca3f6f66f6c9801a6120cb7897b3754ab2316c37a416a9c

namespace CubicDescentAssembly
open Polynomial CubicComponentBalance CubicRamification
open CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
noncomputable section
attribute [-instance] positionFieldComm
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- Regeneration forces every entirely missing fibre to contain source
infinity. The bound is strict and holds in any positive degree. -/
theorem regenerative_missing_fibre (ι : BaseLine →+* K) (u : positionField) (V : Ambient)
    (P Q : longitudinal) (unit : Q*P-P*Q=1) (d : ℕ) (pos : 0<d)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=d)
    (regenerates : generatedOverParameter u V=generatedOverParameter (embedChart P) (embedChart Q))
    (b : Option K) (miss : ∀ a : K, a≠0 →
      fibreValue ((positionLineEquiv u).num.map ι) ((positionLineEquiv u).denom.map ι) a≠b) :
    let v := positionLineEquiv u
    ∃ (t : Option BaseLine) (l : BaseLine) (i : ℕ), t.map ι=b ∧ l≠0 ∧ i<d ∧
      pointFactor v.num v.denom t=C l*X^i := by
  intro v
  obtain ⟨t,tb,l,i,ln,cap,form⟩ := missing_fibre_descends_monomial ι v d pos degree b miss
  refine ⟨t,l,i,tb,ln,lt_of_le_of_ne cap ?_,form⟩
  intro same
  let N := v.num.map ι
  let D := v.denom.map ι
  have cop : IsCoprime N D := v.isCoprime_num_denom.map (Polynomial.mapRingHom ι)
  have red (zero : D.eval 0=0) : N.eval 0≠0 := by
    intro num
    obtain ⟨p,q,eqn⟩ := cop
    have val := congrArg (eval (0 : K)) eqn
    simp [num,zero] at val
  have mapped : (pointFactor v.num v.denom t).map ι=pointFactor N D b := by
    rw [← tb]
    cases t <;> simp [pointFactor,N,D,Polynomial.map_sub,Polynomial.map_mul,map_C]
  have geom : pointFactor N D b=C (ι l)*X^d := by rw [← mapped,form,same]; simp
  have rt : (pointFactor N D b).eval 0=0 := by simp [geom,show d≠0 by omega]
  have ix := (finite_fibre_index N D 0 b red rt).2
  have lc := (map_ne_zero_iff ι ι.injective).mpr ln
  have ord : (X^d : Polynomial K).rootMultiplicity 0=d := by
    simpa only [map_zero,sub_zero] using rootMultiplicity_X_sub_C_pow (0 : K) d
  rw [geom,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr lc) (pow_ne_zero _ X_ne_zero)),
    rootMultiplicity_C,zero_add,ord] at ix
  have changeBase := finite_index_base_change ι v.num v.denom 0
  rw [map_zero] at changeBase
  exact totally_ramified_zero_no_regeneration u V d pos P Q unit degree (changeBase.symm.trans ix) regenerates

/-- There is a unique target value through source infinity. Coefficients in
the top degree recover it for any reduced positive-degree rational map. -/
theorem low_degree_fibre_unique {k : Type*} [Field k] (v : RatFunc k) (d : ℕ) (pos : 0<d)
    (degree : max v.num.natDegree v.denom.natDegree=d) (s t : Option k)
    (first : (pointFactor v.num v.denom s).natDegree<d)
    (last : (pointFactor v.num v.denom t).natDegree<d) : s=t := by
  classical
  have live : v.num.coeff d≠0 ∨ v.denom.coeff d≠0 := by
    rcases le_total v.num.natDegree v.denom.natDegree with le|le
    · rw [max_eq_right le] at degree
      exact Or.inr (by rw [← degree,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr v.denom_ne_zero)
    · rw [max_eq_left le] at degree
      have nn : v.num≠0 := by intro z; rw [z,natDegree_zero] at degree; omega
      exact Or.inl (by rw [← degree,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nn)
  let value : Option k := if v.denom.coeff d=0 then none else some (v.num.coeff d/v.denom.coeff d)
  have unique (w : Option k) (low : (pointFactor v.num v.denom w).natDegree<d) : w=value := by
    have top := coeff_eq_zero_of_natDegree_lt low
    cases w with
    | none =>
      change v.denom.coeff d=0 at top
      simp [value,top]
    | some w =>
      change (v.num-C w*v.denom).coeff d=0 at top
      rw [coeff_sub,coeff_C_mul,sub_eq_zero] at top
      have den : v.denom.coeff d≠0 := by
        intro dead
        exact (live.resolve_right (fun no => no dead)) (by simpa [dead] using top)
      simp [value,den,(div_eq_iff den).mpr top]
  exact (unique s first).trans (unique t last).symm

/-- Two different geometric target fibres cannot both miss the physical
source chart of an actually regenerated rational position. -/
theorem at_most_one_missing_fibre (ι : BaseLine →+* K) (u : positionField) (V : Ambient)
    (P Q : longitudinal) (unit : Q*P-P*Q=1) (d : ℕ) (pos : 0<d)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=d)
    (regenerates : generatedOverParameter u V=generatedOverParameter (embedChart P) (embedChart Q))
    (b c : Option K) : let v := positionLineEquiv u
    (∀ a : K, a≠0 → fibreValue (v.num.map ι) (v.denom.map ι) a≠b) →
    (∀ a : K, a≠0 → fibreValue (v.num.map ι) (v.denom.map ι) a≠c) → b=c := by
  intro v hb hc
  obtain ⟨s,ls,i,sb,ns,ib,fs⟩ := regenerative_missing_fibre ι u V P Q unit d pos degree regenerates b hb
  obtain ⟨t,lt,j,tc,nt,jc,ft⟩ := regenerative_missing_fibre ι u V P Q unit d pos degree regenerates c hc
  have diff := low_degree_fibre_unique v d pos degree s t
    (by rw [fs,natDegree_C_mul ns,natDegree_X_pow]; exact ib)
    (by rw [ft,natDegree_C_mul nt,natDegree_X_pow]; exact jc)
  exact sb.symm.trans ((congrArg (Option.map ι) diff).trans tc)

#print axioms regenerative_missing_fibre
#print axioms low_degree_fibre_unique
#print axioms at_most_one_missing_fibre
end
end CubicDescentAssembly
