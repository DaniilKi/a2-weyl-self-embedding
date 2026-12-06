import DescentTripleTarget

namespace CubicDescentAssembly
open Polynomial IntermediateField
noncomputable section
variable {k : Type*} [Field k] [CharZero k]

private theorem second_coeff (A s a b : k) :
    (C A*(X-C s)*(X-C a)^2+C b).coeff 2 = -A*(s+2*a) := by
  have expand : C A*(X-C s)*(X-C a)^2+C b =
      C A*X^3 + C (-A*(s+2*a))*X^2 + C (A*(2*s*a+a^2))*X +
        C (b-A*s*a^2) := by
    simp only [map_add,map_sub,map_neg,map_mul,map_pow,map_ofNat]
    ring
  rw [expand]
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

/-- A rational simple companion descends the other, geometric double root
and the entire marked fibre factorization to the initial coefficient field. -/
theorem simple_companion_double_descends {K : Type*} [Field K] [CharZero K]
    (ι : k →+* K) (P : Polynomial k) (degree : P.natDegree=3) (s : k) (a : K)
    (distinct : ι s ≠ a)
    (double : (P.map ι-C (ι (P.eval s))).rootMultiplicity a=2) :
    ∃ b : k, ι b=a ∧ s ≠ b ∧
      P=C P.leadingCoeff*(X-C s)*(X-C b)^2+C (P.eval s) := by
  let F := P.map ι - C (ι (P.eval s))
  have deg : (P.map ι).natDegree=3 := (natDegree_map_eq_of_injective ι.injective _).trans degree
  have fd : F.natDegree=3 := (natDegree_sub_eq_left_of_natDegree_lt (by simp [deg])).trans deg
  have fn : F ≠ 0 := fun h => by simp [h] at fd
  obtain ⟨G,fac,_⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd fn a
  change F.rootMultiplicity a=2 at double
  rw [double] at fac
  have root : F.eval (ι s)=0 := by simp [F,eval_map_apply]
  rw [fac,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at root
  have gRoot : G.IsRoot (ι s) :=
    (mul_eq_zero.mp root).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr distinct))
  obtain ⟨B,eqB⟩ := dvd_iff_isRoot.mpr gRoot
  rw [eqB] at fac
  have bn : B ≠ 0 := fun h => fn (fac.trans (by simp [h]))
  have degB := congrArg natDegree fac
  rw [fd,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (mul_ne_zero (X_sub_C_ne_zero _) bn),
      natDegree_pow,natDegree_X_sub_C,natDegree_mul (X_sub_C_ne_zero _) bn,natDegree_X_sub_C] at degB
  let c := B.coeff 0
  have con : B=C c := eq_C_of_natDegree_eq_zero (by omega)
  rw [con] at fac
  have fLead : F.leadingCoeff=(P.map ι).leadingCoeff := by
    rw [leadingCoeff,fd]
    change (P.map ι-C (ι (P.eval s))).coeff 3=_
    rw [coeff_sub,coeff_C_of_ne_zero (by decide : (3:ℕ) ≠ 0),sub_zero,←deg,coeff_natDegree]
  have lc : ι P.leadingCoeff=c := by
    rw [←leadingCoeff_map_of_injective ι.injective,←fLead,fac]
    simp [leadingCoeff_mul]
  have eqn : P.map ι=C c*(X-C (ι s))*(X-C a)^2+C (ι (P.eval s)) := by
    apply sub_eq_iff_eq_add.mp
    exact fac.trans (by ring)
  have coeff := congrArg (fun H : Polynomial K => H.coeff 2) eqn
  simp only [coeff_map,second_coeff] at coeff
  have cn : c ≠ 0 := lc ▸ (map_ne_zero_iff ι ι.injective).mpr
    (leadingCoeff_ne_zero.mpr (fun h => by simp [h] at degree))
  let b := -(P.coeff 2/P.leadingCoeff+s)/2
  have centre : ι b=a := by
    dsimp [b]
    rw [map_div₀,map_neg,map_add,map_div₀,map_ofNat ι 2,lc,coeff]
    field_simp
    ring
  refine ⟨b,centre,fun h => distinct ((congrArg ι h).trans centre),Polynomial.map_injective ι ι.injective ?_⟩
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    map_C,map_X,lc,centre] using eqn

/-- The universal marked cubic identity, in any characteristic-zero field. -/
theorem marked_chebyshev_identity (z s a : k) (h : s ≠ a) :
    let v := (3*z-s-2*a)/(s-a)
    (z-s)*(z-a)^2 = ((s-a)^3/27)*(v^3-3*v-2) := by
  dsimp
  field_simp [sub_ne_zero.mpr h]
  ring

/-- The marked Chebyshev rational function generates the original target
field, without extending constants or moving the ambient Weyl generators. -/
theorem simple_companion_chebyshev_target_field {K : Type*} [Field K] [CharZero K]
    (ι : k →+* K) (P : Polynomial k) (degree : P.natDegree=3) (s : k) (a : K)
    (distinct : ι s ≠ a)
    (double : (P.map ι-C (ι (P.eval s))).rootMultiplicity a=2) :
    ∃ b : k, ι b=a ∧ s ≠ b ∧
      let v := (3*RatFunc.X-RatFunc.C s-2*RatFunc.C b)/RatFunc.C (s-b)
      positionSpan (algebraMap (Polynomial k) (RatFunc k) P) = positionSpan (v^3-3*v) := by
  obtain ⟨b,hb,sb,fac⟩ := simple_companion_double_descends ι P degree s a distinct double
  refine ⟨b,hb,sb,?_⟩
  let A := algebraMap (Polynomial k) (RatFunc k)
  let v := (3*RatFunc.X-RatFunc.C s-2*RatFunc.C b)/RatFunc.C (s-b)
  let Z := v^3-3*v
  let c := P.leadingCoeff*(s-b)^3/27
  have top : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at degree)
  have nz : RatFunc.C c ≠ 0 := (map_ne_zero_iff _ RatFunc.C_injective).mpr
    (div_ne_zero (mul_ne_zero top (pow_ne_zero _ (sub_ne_zero.mpr sb))) (by norm_num))
  have sbr : RatFunc.C s ≠ RatFunc.C b := RatFunc.C_injective.ne sb
  have ident := marked_chebyshev_identity RatFunc.X (RatFunc.C s) (RatFunc.C b) sbr
  have image : A P = RatFunc.C c * (Z-2) + RatFunc.C (P.eval s) := by
    have mapped := congrArg A fac
    simp only [A,map_add,map_mul,map_pow,map_sub,RatFunc.algebraMap_C,RatFunc.algebraMap_X] at mapped
    change A P = _ at mapped
    rw [mapped]
    dsimp [c,Z,v]
    simp only [map_div₀,map_mul,map_pow,map_sub,map_ofNat]
    linear_combination RatFunc.C P.leadingCoeff * ident
  change positionSpan (A P) = positionSpan Z
  have gen (w : RatFunc k) : w ∈ positionSpan w := IntermediateField.subset_adjoin k _ (Set.mem_singleton _)
  have two (S : IntermediateField k (RatFunc k)) : (2 : RatFunc k) ∈ S := by
    simpa only [one_add_one_eq_two] using S.add_mem S.one_mem S.one_mem
  apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
  · rw [image]
    exact (positionSpan Z).add_mem ((positionSpan Z).mul_mem ((positionSpan Z).algebraMap_mem c)
      ((positionSpan Z).sub_mem (gen Z) (two _))) ((positionSpan Z).algebraMap_mem _)
  · let S := positionSpan (A P)
    have h := S.add_mem (S.div_mem (S.sub_mem (gen (A P)) (S.algebraMap_mem (P.eval s)))
      (S.algebraMap_mem c)) (two S)
    change (A P-RatFunc.C (P.eval s))/RatFunc.C c+2 ∈ S at h
    rw [image,add_sub_cancel_right,mul_div_cancel_left₀ _ nz,sub_add_cancel] at h
    exact h

#print axioms simple_companion_double_descends
#print axioms marked_chebyshev_identity
#print axioms simple_companion_chebyshev_target_field
end
end CubicDescentAssembly
