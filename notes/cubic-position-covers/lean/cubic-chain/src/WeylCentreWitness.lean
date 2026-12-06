import PrimeRows
import AffineWitness

namespace BirationalBridge
open AlgebraicAnalysis AlgebraicAnalysis.Weyl CubicComponentBalance
open AlgebraicAnalysis.Weyl.IteratedEquivalence AlgebraicAnalysis.Weyl.PBW
noncomputable section
variable {k D : Type*} [Field k] [DivisionRing D]
private abbrev Poly2 (k : Type*) [Field k] := MvPolynomial (Fin 2) k

private theorem pbw_rows (p : ℕ) (hp : 0<p) (φ : Affine k →+* D)
    (u d : D) (hu : φ (generator k 1 (.inl 0))=u) (hd : φ (generator k 1 (.inr 0))=d)
    (f : Poly2 k →+* D) (cf : ∀ a : k, f (MvPolynomial.C a)=φ (algebraMap k _ a))
    (fu : f (MvPolynomial.X 0)=u^p) (fd : f (MvPolynomial.X 1)=d^p)
    (cu : ∀ a, Commute (f a) u) (w : Affine k) :
    ∃ c : ℕ → ℕ → Poly2 k, φ w = rowValue p u d (fun j i => f (c j i)) := by
  classical
  let HasRow := fun x : D => ∃ c : ℕ → ℕ → Poly2 k, x = rowValue p u d (fun j i => f (c j i))
  have hz : HasRow 0 := ⟨fun _ _ => 0,by simp [rowValue]⟩
  have ha {x y : D} : HasRow x → HasRow y → HasRow (x+y) := by
    rintro ⟨c,rfl⟩ ⟨e,rfl⟩
    exact ⟨fun j i => c j i+e j i,by simp [rowValue,add_mul,Finset.sum_add_distrib]⟩
  have mon (s : k) (i j : ℕ) : HasRow (φ (algebraMap k _ s)*u^i*d^j) := by
    let a : Poly2 k := MvPolynomial.C s * MvPolynomial.X 0^(i/p) * MvPolynomial.X 1^(j/p)
    refine ⟨fun n m => if n=j%p ∧ m=i%p then a else 0,?_⟩
    have split : φ (algebraMap k _ s)*u^i*d^j = f a*u^(i%p)*d^(j%p) := by
      have mv : Commute ((d^p)^(j/p)) (u^(i%p)) := by
        rw [← fd]
        exact ((cu _).pow_left _).pow_right _
      simp only [a,map_mul,map_pow,cf,fu,fd]
      rw [mul_assoc (_*_) ((d^p)^(j/p)) _, mv.eq]
      simp only [← mul_assoc, ← pow_mul]
      rw [mul_assoc _ (u^(p*(i/p))) (u^(i%p)),← pow_add,Nat.div_add_mod,
        mul_assoc _ (d^(p*(j/p))) (d^(j%p)),← pow_add,Nat.div_add_mod]
    rw [split]
    simp [rowValue,apply_ite,ite_and,Finset.sum_ite_irrel,Finset.mem_range,
      Nat.mod_lt _ hp]
  let basis := presentedPBWBasis k 1
  have single (m : PhaseVar 1 →₀ ℕ) (s : k) : HasRow (φ (s • basis m)) := by
    simp only [basis,presentedPBWBasis_apply,presentedOrderedMonomial,map_one,one_mul,
      Algebra.smul_def,map_mul,map_pow]
    change HasRow (φ (algebraMap k _ s) * (φ (generator k 1 (.inl 0))^_ * φ (generator k 1 (.inr 0))^_))
    rw [hu,hd,← mul_assoc]
    exact mon s _ _
  change HasRow (φ w)
  rw [← basis.linearCombination_repr w,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  apply Finset.sum_induction _ _ (fun _ _ hx hy => ha hx hy) hz
  intro m _
  exact single m _

/-- In any characteristic-p division realization, a central member of the
division closure of a rank-one Weyl pair has a polynomial-centre denominator.
The hypotheses identify the two Frobenius coordinates and their commutation. -/
theorem centre_fraction_of_weyl_closure (p : ℕ) [Fact p.Prime] [CharP D p]
    (φ : Affine k →+* D)
    (u d : D) (hu : φ (generator k 1 (.inl 0))=u) (hd : φ (generator k 1 (.inr 0))=d)
    (br : d*u-u*d=1) (f : MvPolynomial (Fin 2) k →+* D)
    (cf : ∀ a : k, f (MvPolynomial.C a)=φ (algebraMap k _ a))
    (fu : f (MvPolynomial.X 0)=u^p) (fd : f (MvPolynomial.X 1)=d^p)
    (cu : ∀ a, Commute (f a) u) (cd : ∀ a, Commute (f a) d)
    (z : D) (zu : Commute z u) (zd : Commute z d)
    (mem : z ∈ Subfield.closure (Set.range φ)) :
    ∃ a b : MvPolynomial (Fin 2) k, f b ≠ 0 ∧ z*f b = f a := by
  let := BernsteinSymbol.isNoetherian_right k 1
  let opMap : Affine k →ₗ[(Affine k)ᵐᵒᵖ] (Affine k)ᵐᵒᵖ :=
    { toFun := MulOpposite.op, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let : IsNoetherianRing (Affine k)ᵐᵒᵖ :=
    isNoetherian_of_surjective opMap (LinearMap.range_eq_top.mpr MulOpposite.op_surjective)
  obtain ⟨a,b,bn,eqn⟩ := clear_noetherian_image φ mem
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨ac,ha⟩ := pbw_rows p hp φ u d hu hd f cf fu fd cu a
  obtain ⟨bc,hb⟩ := pbw_rows p hp φ u d hu hd f cf fu fd cu b
  apply centre_witness_of_rows p u d br f cu cd z zu zd ac bc
  · rw [← hb]
    exact bn
  · rwa [← ha,← hb]

end
end BirationalBridge

#print axioms BirationalBridge.centre_fraction_of_weyl_closure
