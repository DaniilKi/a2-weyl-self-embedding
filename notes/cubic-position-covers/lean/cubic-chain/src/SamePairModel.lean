import SamePairWords
import SquareReduction

namespace BirationalBridge
open Polynomial AlgebraicAnalysis.OreAssociativity
noncomputable section
universe u

structure AffineWordData where
  n : ℕ
  rows : Fin 2 → MarkedWords n
  num : Fin 2 → MarkedWords n
  den : Fin 2 → MarkedWords n

namespace AffineWordData
variable (m : AffineWordData) {R : Type*} [CommRing R]

def pair (c : Fin m.n → R) (j : Fin 2) := evalWords c (m.rows j)
def numerator (c : Fin m.n → R) (j : Fin 2) := operatorEval c (m.pair c) (m.num j)
def denominator (c : Fin m.n → R) (j : Fin 2) := operatorEval c (m.pair c) (m.den j)

structure Retained (c : Fin m.n → R) : Prop where
  unit : m.pair c 1 * m.pair c 0 - m.pair c 0 * m.pair c 1 = 1
  inverseWord : ∀ j, ordinaryLetters R j * m.denominator c j = m.numerator c j
  regular : ∀ j, IsRightRegular (m.denominator c j)

end AffineWordData

structure SamePairModel {K : Type u} [Field K] (g : Fin 2 → IntegralWeyl K) where
  words : AffineWordData
  A : Subalgebra ℤ K
  finiteType : Algebra.FiniteType ℤ A
  coeff : Fin words.n → A
  physical : ∀ j, words.pair (fun l => (coeff l : K)) j = g j
  retained : ∀ {T : Type u} [CommRing T] [Nontrivial T] (f : A →+* T),
    words.Retained (fun j => f (coeff j))

private theorem eval_coord {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (j : Fin 2) :
    evalWords c (FreeAlgebra.ι ℤ (.inl j))=ordinaryLetters R j := by
  rw [← operatorEval_ordinary]
  simp [operatorEval]

/-- Compile both ambient rows and both right inverse expressions against
one list of scalar letters; the numerator and denominator words continue
to be evaluated *in the retained pair* at every specialization. -/
theorem spread_actual_words {K : Type u} [Field K] (g : Fin 2 → IntegralWeyl K)
    (row a b : Fin 2 → CoeffWord K) (r : ∀ j, (row j).run id (ordinaryLetters K)=g j)
    (br : g 1*g 0-g 0*g 1=1) (inv : ∀ j, ordinaryLetters K j*(b j).run id g=(a j).run id g)
    (nz : ∀ j, (b j).run id g≠0) : Nonempty (SamePairModel g) := by
  classical
  let t := Finset.univ.biUnion (fun j : Fin 2 => ((row j).coeffs ∪ (a j).coeffs) ∪ (b j).coeffs)
  let s := insert (0:K) t
  let e := Fintype.equivFin (↥s)
  let index (k : K) := e (if h : k ∈ s then ⟨k,h⟩ else ⟨0,Finset.mem_insert_self ..⟩)
  let c (j : Fin (Fintype.card ↥s)) := (e.symm j).val
  have held {k : K} (h : k ∈ t) : c (index k)=k := by
    have hs : k ∈ s := Finset.mem_insert_of_mem h
    simp [c,index,hs]
  let m : AffineWordData := ⟨_,fun j => (row j).encode index,fun j => (a j).encode index,fun j => (b j).encode index⟩
  have rowEq (j : Fin 2) : m.pair c j=g j := by
    change evalWords c ((row j).encode index)=_
    rw [← operatorEval_ordinary,CoeffWord.run_encode index c id _ _ (fun k h => held
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_union_left _ (Finset.mem_union_left _ h)⟩)),r]
  have ac (j : Fin 2) : m.numerator c j=(a j).run id g := by
    change operatorEval c (m.pair c) ((a j).encode index)=_
    rw [funext rowEq]
    exact CoeffWord.run_encode _ _ _ _ _ (fun k h => held (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,Finset.mem_union_left _ (Finset.mem_union_right _ h)⟩))
  have bc (j : Fin 2) : m.denominator c j=(b j).run id g := by
    change operatorEval c (m.pair c) ((b j).encode index)=_
    rw [funext rowEq]
    exact CoeffWord.run_encode _ _ _ _ _ (fun k h => held (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,Finset.mem_union_right _ h⟩))
  let dw := fun j => insertOperators m.rows (m.den j)
  let nw := fun j => insertOperators m.rows (m.num j)
  have dval {T : Type u} [CommRing T] (v : Fin m.n → T) (j : Fin 2) :
      evalWords v (dw j)=m.denominator v j := eval_insertOperators .. 
  have nval {T : Type u} [CommRing T] (v : Fin m.n → T) (j : Fin 2) :
      evalWords v (nw j)=m.numerator v j := eval_insertOperators ..
  obtain ⟨A,fg,u,uc,transfer,regular⟩ := regular_word_model c dw (fun j => by rw [dval,bc]; exact nz j)
  refine ⟨⟨m,A,fg,u,fun j => ?_,?_⟩⟩
  · have same : (fun l => (u l : K))=c := funext uc
    rw [same,rowEq]
  intro T _ _ f
  let v := fun j => f (u j)
  have move (s t : MarkedWords m.n) (h : evalWords c s=evalWords c t) : evalWords v s=evalWords v t := by
    rw [← eval_base_change f u,← eval_base_change f u]
    exact congrArg _ (transfer _ _ h)
  have unit := move (m.rows 1*m.rows 0-m.rows 0*m.rows 1) 1 (by
    simp only [map_sub,map_mul,map_one]
    change m.pair c 1*m.pair c 0-m.pair c 0*m.pair c 1=1
    rwa [rowEq,rowEq])
  refine ⟨?_,fun j => ?_,fun j => (dval v j) ▸ regular f j⟩
  · change evalWords v (m.rows 1)*evalWords v (m.rows 0)-evalWords v (m.rows 0)*evalWords v (m.rows 1)=1
    simpa only [map_sub,map_mul,map_one] using unit
  · have eq := move (FreeAlgebra.ι ℤ (.inl j)*dw j) (nw j) (by rw [map_mul,eval_coord,dval,nval,bc,ac]; exact inv j)
    simpa only [map_mul,eval_coord,dval,nval] using eq

end
end BirationalBridge

#print axioms BirationalBridge.spread_actual_words
