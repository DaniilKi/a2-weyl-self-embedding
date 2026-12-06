import SamePairFrobenius
import PhysicalPrime
import WeylSlices

namespace BirationalBridge
open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Universal
open OreLocalization MulOpposite nonZeroDivisors MvPolynomial
noncomputable section
universe u
attribute [local instance] GoodPairPrime.field GoodPairPrime.algClosed GoodPairPrime.char
variable {k : Type u} [Field k]

local instance : Algebra k (IntegralWeyl k) :=
  Weyl.Ore.ScalarAlgebra.normalOreAlgebra (polyDeriv k) (fun _ => Polynomial.derivative_C)

private theorem division_realization (k : Type u) [Field k] :
    ∃ (D : Type u) (_ : DivisionRing D) (i : IntegralWeyl k →+* D), Function.Injective i := by
  let W := Affine k
  let := BernsteinSymbol.isNoetherian_right k 1
  let : OreSet Wᵐᵒᵖ⁰ := (OreRightIntersection.rightOreCondition_iff_nonempty_oreSet.mp
    (OreRightIntersection.rightOreCondition_of_isNoetherian (R := Affine k))).some
  let D := (OreLocalization Wᵐᵒᵖ⁰ Wᵐᵒᵖ)ᵐᵒᵖ
  let num : Wᵐᵒᵖ →+* OreLocalization Wᵐᵒᵖ⁰ Wᵐᵒᵖ := numeratorRingHom
  let ι : W →+* D := num.op.comp (RingEquiv.opOp _).toRingHom
  have inj : Function.Injective ι := by
    intro a b e
    apply MulOpposite.op_injective
    exact OreLocalization.numeratorHom_inj (R := Wᵐᵒᵖ) (S := Wᵐᵒᵖ⁰) (fun _ h => h.1) (congrArg unop e)
  obtain ⟨e,_,_,_⟩ := affine_normal_model k
  exact ⟨D,inferInstance,ι.comp e.symm.toRingHom,inj.comp e.symm.injective⟩

private theorem unitPairMap (g : Fin 2 → IntegralWeyl k) (br : g 1*g 0-g 0*g 1=1) :
    ∃ φ : Affine k →ₐ[k] IntegralWeyl k,
      φ (generator k 1 (.inl 0))=g 0 ∧ φ (generator k 1 (.inr 0))=g 1 := by
  let z : PhaseVar 1 → IntegralWeyl k := Sum.elim (fun _ => g 0) (fun _ => g 1)
  have rev : g 0*g 1-g 1*g 0= -1 := by rw [← br,neg_sub]
  have rel (i j : PhaseVar 1) : ringCommutator (z i) (z j)=algebraMap k _ (Matrix.J (Fin 1) k i j) := by
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [z,ringCommutator,Matrix.J,br,rev]
  exact ⟨freeWeylLift _ z rel,freeWeylLift_generator ..,freeWeylLift_generator ..⟩

set_option maxHeartbeats 1000000 in
/-- Division generation and the unit Jacobian are discharged for the same
two rows at the selected prime. Both ambient Frobenius coordinates have
polynomial inverses in the two reduced output coordinates. -/
theorem GoodPairPrime.centre_automorphism {R : Type u} [CommRing R] {m : AffineWordData}
    {c : Fin m.n → R} {N : ℕ} {s : R} (G : GoodPairPrime R m c N s) :
    ∃ F : Fin 2 → Plane G.k,
      (∀ j, standardCentre G.k G.p (F j)=(m.pair (fun l => G.point (c l)) j)^G.p) ∧
      planeBracket (F 0) (F 1)=1 ∧ Function.Bijective (aeval (R := G.k) F) := by
  obtain ⟨F,vals,jacOne⟩ := G.geometric_coordinates
  let p := G.p
  let cc := fun l => G.point (c l)
  let g := m.pair cc
  let f : Plane G.k →ₐ[G.k] Plane G.k := aeval F
  have hj : IsUnit (jac (f (X 0)) (f (X 1))) := by
    change IsUnit (jac (aeval (R := G.k) F (X 0)) (aeval (R := G.k) F (X 1)))
    rw [aeval_X,aeval_X]
    change IsUnit (planeBracket (F 0) (F 1))
    rw [jacOne]; exact isUnit_one
  have fi := keller_plane_injective f hj
  refine ⟨F,vals,jacOne,fi,?_⟩
  obtain ⟨D,dr,i,ii⟩ := division_realization G.k
  let : Fact p.Prime := ⟨G.prime⟩
  let : CharP D p := charP_of_injective_ringHom (f:=i.comp (scalarLetter G.k)) (i.comp (scalarLetter G.k)).injective p
  obtain ⟨φ,h0,h1⟩ := unitPairMap g G.geometric.unit
  let ρ := i.comp φ.toRingHom
  let emb := i.comp (standardCentre G.k p)
  let L := Subfield.closure (Set.range ρ)
  have memWord (w : MarkedWords m.n) : i (operatorEval cc g w) ∈ L := by
    induction w using FreeAlgebra.induction ℤ (Fin 2 ⊕ Fin m.n) with
    | grade0 z =>
      change i (operatorEval cc g (z : MarkedWords m.n)) ∈ L
      rw [map_intCast,map_intCast]
      exact L.intCast_mem z
    | grade1 j =>
      apply Subfield.subset_closure
      rcases j with j|j
      · fin_cases j
        · exact ⟨_,(congrArg i h0).trans (by simp [operatorEval])⟩
        · exact ⟨_,(congrArg i h1).trans (by simp [operatorEval])⟩
      · exact ⟨algebraMap G.k _ (cc j), (congrArg i (φ.commutes (cc j))).trans (by simp [operatorEval]; rfl)⟩
    | mul a b ha hb => simpa only [map_mul] using L.mul_mem ha hb
    | add a b ha hb => simpa only [map_add] using L.add_mem ha hb
  have ordin (j : Fin 2) : i (ordinaryLetters G.k j) ∈ L := by
    let d := m.denominator cc j
    have nz : d≠0 := fun h => zero_ne_one ((G.geometric.regular j) (show 0*d=1*d by rw [h]; simp))
    have nonzero : i d≠0 := fun h => nz (ii (h.trans i.map_zero.symm))
    have frac := L.div_mem (memWord (m.num j)) (memWord (m.den j))
    have eq : i (m.numerator cc j)/i d=i (ordinaryLetters G.k j) :=
      (div_eq_iff nonzero).mpr ((congrArg i (G.geometric.inverseWord j)).symm.trans (map_mul i _ _))
    exact eq ▸ frac
  have scalar (a : G.k) : emb (f (C a))=ρ (algebraMap G.k _ a) := by
    change i (standardCentre G.k p (aeval F (C a)))=i (φ (algebraMap G.k _ a))
    rw [aeval_C,φ.commutes]; exact congrArg i (standardCentre_coeff p a)
  have fv (j : Fin 2) : emb (f (X j))=(i (g j))^p := by
    change i (standardCentre G.k p (aeval F (X j)))=_
    rw [aeval_X,vals,map_pow]
  have central (a : Plane G.k) (y : IntegralWeyl G.k) : Commute (emb a) (i y) :=
    (standardCentre_central p a y).map i
  have coords (j : Fin 2) : X j ∈ f.range := by
    have member : emb (X j) ∈ L := by
      change i (standardCentre G.k p (X j)) ∈ L
      rw [standardCentre_coord,map_pow]
      exact L.pow_mem (ordin j) _
    obtain ⟨a,b,bn,eqn⟩ := centre_fraction_of_weyl_closure p ρ (i (g 0)) (i (g 1))
      (congrArg i h0) (congrArg i h1)
      (by simpa only [map_sub,map_mul,map_one] using congrArg i G.geometric.unit)
      (emb.comp f.toRingHom) scalar (fv 0) (fv 1) (fun a => central (f a) (g 0)) (fun a => central (f a) (g 1))
      (emb (X j)) (central (X j) (g 0)) (central (X j) (g 1)) member
    apply keller_plane_mem f fi hj
    refine ⟨a,b,fun e => bn (by simp [e]),(ii.comp (standardCentre_injective p G.prime.pos)) ?_⟩
    change emb (f a)=emb (f b * X j)
    rw [mul_comm,map_mul]; exact eqn.symm
  intro a
  change a ∈ f.range
  induction a using MvPolynomial.induction_on with
  | C a => exact f.range.algebraMap_mem a
  | add a b ha hb => exact f.range.add_mem ha hb
  | mul_X a j ha => exact f.range.mul_mem ha (coords j)

end
end BirationalBridge

#print axioms BirationalBridge.GoodPairPrime.centre_automorphism
