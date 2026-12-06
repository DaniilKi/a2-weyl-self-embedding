import RegularWitness
import AlgebraicAnalysis.Weyl.Ore.ScalarAlgebra
import Mathlib.Algebra.CharP.Invertible

namespace BirationalBridge
open Polynomial AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.OreDivision
noncomputable section
variable {R : Type*} [CommRing R]

local notation "NF" => normalForm (polyDeriv _)
private abbrev c := normalCoefficient (polyDeriv R)
private abbrev x := normalCoefficient (polyDeriv R) (X : R[X])
private abbrev d := normalVariable (polyDeriv R)

private theorem dx : d (R := R)*x-x*d=1 := by
  rw [d,x,normalVariable_mul_coefficient,add_sub_cancel_left]
  change normalCoefficient (polyDeriv R) (derivative X)=1
  rw [derivative_X,map_one]

private theorem x_comm (q : R[X][X]) : NF q*x-x*NF q=NF q.derivative := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add,normalForm_add,normalForm_add,← ha,← hb]; noncomm_ring
  | monomial n a =>
    have ax : x*c a=c a*x := (Commute.all (X : R[X]) a).map (normalCoefficient (polyDeriv R))
    cases n with
    | zero =>
      simp only [normalForm_monomial,pow_zero,mul_one,derivative_monomial,Nat.cast_zero,mul_zero,
        monomial_zero_right,normalForm_zero]
      exact sub_eq_zero.mpr ax.symm
    | succ n =>
      have h := OreAmbient.commutator_pow_succ (-x) d
        (show (-x)*d-d*(-x)=1 by rw [← dx (R := R)]; noncomm_ring) n
      have eq : d^(n+1)*x-x*d^(n+1) = ((n+1 : ℕ) : IntegralWeyl R)*d^n := by
        rw [← nsmul_eq_mul,← h]; noncomm_ring
      rw [normalForm_monomial,derivative_monomial_succ,normalForm_monomial,map_mul,map_add,map_natCast,map_one]
      change c a*d^(n+1)*x - x*(c a*d^(n+1)) = c a*((n:IntegralWeyl R)+1)*d^n
      rw [← mul_assoc x,ax,mul_assoc,mul_assoc,mul_assoc,← mul_sub,eq,Nat.cast_add,Nat.cast_one]

private theorem d_comm_coeff (q : R[X][X]) (j : ℕ) :
    ((normalFormAddEquiv (polyDeriv R)).symm (d*NF q-NF q*d)).coeff j = (q.coeff j).derivative := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [normalForm_add,show d*(NF a+NF b)-(NF a+NF b)*d=(d*NF a-NF a*d)+(d*NF b-NF b*d) by noncomm_ring,
      map_add,coeff_add,ha,hb,coeff_add,map_add]
  | monomial n a =>
    have term : d*NF (monomial n a)-NF (monomial n a)*d=NF (monomial n a.derivative) := by
      rw [normalForm_monomial,normalForm_monomial,← mul_assoc,normalVariable_mul_coefficient,add_mul]
      change c a*d*d^n+c a.derivative*d^n-c a*d^n*d = c a.derivative*d^n
      rw [mul_assoc (c a) d,((Commute.refl d).pow_right n).eq,← mul_assoc]; abel
    rw [term]
    change ((normalFormAddEquiv (polyDeriv R)).symm ((normalFormAddEquiv _) _)).coeff j=_
    rw [AddEquiv.symm_apply_apply,coeff_monomial,coeff_monomial]
    split <;> simp_all

private theorem dvd_indices {T : Type*} [CommRing T] (p : ℕ) [Fact p.Prime] [CharP T p]
    (a : T[X]) (zero : a.derivative=0) {i : ℕ} (mem : i∈a.support) : p∣i := by
  cases i with
  | zero => exact dvd_zero _
  | succ n =>
    by_contra notdvd
    have unit : IsUnit ((n+1 : ℕ) : T) := (CharP.isUnit_natCast_iff (Fact.out : p.Prime)).mpr notdvd
    have h := congrArg (fun w : T[X] => w.coeff n) zero
    simp only [coeff_derivative,coeff_zero] at h
    exact (mem_support_iff.mp mem) (unit.mul_left_injective (by simpa using h))

/-- Explicit PBW support test for the centre over every coefficient ring
of prime characteristic, including rings with nonzero nilpotents. -/
theorem central_support (p : ℕ) [Fact p.Prime] [CharP R p] (q : R[X][X])
    (cx : Commute (NF q) x) (cd : Commute (NF q) d) :
    ∀ j ∈ q.support, p∣j ∧ ∀ i ∈ (q.coeff j).support, p∣i := by
  have zero : q.derivative=0 := normalForm_injective _ ((x_comm q).symm.trans
    ((sub_eq_zero.mpr cx.eq).trans (normalForm_zero _).symm))
  intro j hj
  have h := d_comm_coeff q j
  rw [cd.symm.eq,sub_self,map_zero,coeff_zero] at h
  exact ⟨dvd_indices p q zero hj,fun _ hi => dvd_indices p _ h.symm hi⟩

local instance : Algebra R (IntegralWeyl R) :=
  Weyl.Ore.ScalarAlgebra.normalOreAlgebra (polyDeriv R) (fun _ => derivative_C)

/-- Every central output in ordinary PBW normal form is an actual word in
the standard Frobenius coordinates over the *same* coefficient ring. -/
theorem frobenius_centre_word (p : ℕ) [Fact p.Prime] [CharP R p]
    (w : IntegralWeyl R) (cx : Commute w x) (cd : Commute w d)
    (z : Fin 2 → IntegralWeyl R) (z0 : z 0=x^p) (z1 : z 1=d^p) :
    ∃ a : TwoWords R, FreeAlgebra.lift R z a=w := by
  obtain ⟨q,rfl⟩ := normalForm_surjective (polyDeriv R) w
  have supp := central_support p q cx cd
  let E := FreeAlgebra.lift R z
  let T := E.range
  have xp : x^p ∈ T := ⟨FreeAlgebra.ι R 0,by simp [E,z0]⟩
  have dp : d^p ∈ T := ⟨FreeAlgebra.ι R 1,by simp [E,z1]⟩
  change NF q ∈ T
  rw [← sum_monomial_eq q,Polynomial.sum]
  change (normalFormAddEquiv (polyDeriv R)) _ ∈ T
  rw [map_sum]
  apply T.sum_mem
  intro j hj
  obtain ⟨u,hu⟩ := (supp j hj).1
  change NF (monomial j (q.coeff j)) ∈ T
  rw [normalForm_monomial]
  apply T.mul_mem _ (show d^j∈T by rw [hu,pow_mul]; exact T.pow_mem dp u)
  rw [← sum_monomial_eq (q.coeff j),Polynomial.sum]
  rw [map_sum]
  apply T.sum_mem
  intro i hi
  obtain ⟨v,hv⟩ := (supp j hj).2 i hi
  rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,hv,pow_mul]
  exact T.mul_mem (T.algebraMap_mem _) (T.pow_mem xp v)

/-- The two retained right-denominator identities give the actual two
Frobenius output words over the intermediate coefficient ring. -/
theorem ordinary_centre_outputs (p : ℕ) [Fact p.Prime] [CharP R p]
    (g : Fin 2 → IntegralWeyl R) (pair : g 1*g 0-g 0*g 1=1)
    (a b : Fin 2 → TwoWords R)
    (rx : normalCoefficient (polyDeriv R) X * FreeAlgebra.lift R g (b 0)=FreeAlgebra.lift R g (a 0))
    (rd : normalVariable (polyDeriv R) * FreeAlgebra.lift R g (b 1)=FreeAlgebra.lift R g (a 1))
    (reg : ∀ j, IsRightRegular (FreeAlgebra.lift R g (b j)))
    (z : Fin 2 → IntegralWeyl R) (z0 : z 0=(normalCoefficient (polyDeriv R) X)^p)
    (z1 : z 1=(normalVariable (polyDeriv R))^p) :
    ∀ j, ∃ w : TwoWords R, FreeAlgebra.lift R z w = (g j)^p := by
  let scalar := (normalCoefficient (polyDeriv R)).comp (C : R →+* R[X])
  have zero : (p:IntegralWeyl R)=0 := by
    simpa only [map_natCast,map_zero] using congrArg scalar (CharP.cast_eq_zero R p)
  have left := frobenius_commutes_of_right_words p (Fact.out : p.Prime).pos zero
    (g 0) (g 1) x pair g rfl rfl (a 0) (b 0) rx (reg 0)
  have right := frobenius_commutes_of_right_words p (Fact.out : p.Prime).pos zero
    (g 0) (g 1) d pair g rfl rfl (a 1) (b 1) rd (reg 1)
  intro j
  fin_cases j
  · exact frobenius_centre_word p _ left.1 right.1 z z0 z1
  · exact frobenius_centre_word p _ left.2 right.2 z z0 z1

/-- A word over a scalar quotient lifts through every compatible
specialization of its two letters. This applies to Frobenius words lifted
from R/(p) to the R/(p²) divided-commutator model. -/
theorem lift_coefficient_word {T A B : Type*} [CommRing T] [Ring A] [Ring B]
    [Algebra T A] [Algebra R B] (f : T →+* R) (sur : Function.Surjective f) (π : A →+* B)
    (scalars : ∀ t, π (algebraMap T A t)=algebraMap R B (f t))
    (v : Fin 2 → A) (u : Fin 2 → B) (letters : ∀ j, π (v j)=u j) (w : TwoWords R) :
    ∃ q : TwoWords T, π (FreeAlgebra.lift T v q)=FreeAlgebra.lift R u w := by
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    obtain ⟨t,rfl⟩ := sur r
    exact ⟨algebraMap T _ t,by simp [scalars]⟩
  | grade1 j => exact ⟨FreeAlgebra.ι T j,by simp [letters]⟩
  | mul _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨a*b,by simp [ha,hb]⟩
  | add _ _ ha hb =>
    obtain ⟨a,ha⟩ := ha
    obtain ⟨b,hb⟩ := hb
    exact ⟨a+b,by simp [ha,hb]⟩

end
end BirationalBridge

#print axioms BirationalBridge.central_support
#print axioms BirationalBridge.frobenius_centre_word
#print axioms BirationalBridge.ordinary_centre_outputs
#print axioms BirationalBridge.lift_coefficient_word
