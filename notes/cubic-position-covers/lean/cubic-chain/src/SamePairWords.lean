import RegularWitness
import AffineModel

namespace BirationalBridge
open Polynomial AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.OreAssociativity
noncomputable section

def ordinaryLetters (R : Type*) [CommRing R] (j : Fin 2) : IntegralWeyl R :=
  if j=0 then normalCoefficient (polyDeriv R) X else normalVariable (polyDeriv R)

def scalarLetter (R : Type*) [CommRing R] : R →+* IntegralWeyl R :=
  (normalCoefficient (polyDeriv R)).comp C

def operatorEval {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (g : Fin 2 → IntegralWeyl R) :
    MarkedWords n →ₐ[ℤ] IntegralWeyl R :=
  FreeAlgebra.lift ℤ (Sum.elim g (fun j => scalarLetter R (c j)))

@[simp] theorem operatorEval_ordinary {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    operatorEval c (ordinaryLetters R)=evalWords c := by
  apply FreeAlgebra.hom_ext
  funext j
  rcases j with j|j <;> simp [operatorEval,evalWords] <;> rfl

def insertOperators {n : ℕ} (g : Fin 2 → MarkedWords n) : MarkedWords n →ₐ[ℤ] MarkedWords n :=
  FreeAlgebra.lift ℤ (Sum.elim g (fun j => FreeAlgebra.ι ℤ (.inr j)))

theorem eval_insertOperators {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (g : Fin 2 → MarkedWords n)
    (w : MarkedWords n) : evalWords c (insertOperators g w)=operatorEval c (fun j => evalWords c (g j)) w := by
  have h : (evalWords c).comp (insertOperators g) = operatorEval c (fun j => evalWords c (g j)) := by
    apply FreeAlgebra.hom_ext
    funext x
    rcases x with j|j <;> simp [insertOperators,operatorEval,evalWords,scalarLetter]
    rfl
  exact DFunLike.congr_fun h w

/-- Explicit finite syntax used only to recover the common list of scalar letters. -/
inductive CoeffWord (K : Type*) where
  | scalar : K → CoeffWord K
  | letter : Fin 2 → CoeffWord K
  | add : CoeffWord K → CoeffWord K → CoeffWord K
  | mul : CoeffWord K → CoeffWord K → CoeffWord K

namespace CoeffWord
variable {K R : Type*} [CommRing R]
def run (f : K → R) (g : Fin 2 → IntegralWeyl R) : CoeffWord K → IntegralWeyl R
  | .scalar k => scalarLetter R (f k)
  | .letter j => g j
  | .add a b => run f g a + run f g b
  | .mul a b => run f g a * run f g b

def coeffs [DecidableEq K] : CoeffWord K → Finset K
  | .scalar k => {k}
  | .letter _ => ∅
  | .add a b | .mul a b => coeffs a ∪ coeffs b

def encode {n : ℕ} (index : K → Fin n) : CoeffWord K → MarkedWords n
  | .scalar k => FreeAlgebra.ι ℤ (.inr (index k))
  | .letter j => FreeAlgebra.ι ℤ (.inl j)
  | .add a b => encode index a + encode index b
  | .mul a b => encode index a * encode index b

theorem run_encode [DecidableEq K] {n : ℕ} (index : K → Fin n) (c : Fin n → R)
    (f : K → R) (g : Fin 2 → IntegralWeyl R) (w : CoeffWord K)
    (agrees : ∀ k ∈ w.coeffs, c (index k)=f k) : operatorEval c g (w.encode index)=w.run f g := by
  induction w with
  | scalar k => simp [encode,operatorEval,run,agrees k (by simp [coeffs])]
  | letter j => simp [encode,operatorEval,run]
  | add a b ha hb =>
    rw [encode,map_add,run,ha, hb] <;> aesop (add simp [coeffs])
  | mul a b ha hb =>
    rw [encode,map_mul,run,ha, hb] <;> aesop (add simp [coeffs])

end CoeffWord

theorem presented_words {K : Type*} [Field K] (φ : Affine K →+* IntegralWeyl K)
    (g : Fin 2 → IntegralWeyl K) (hg0 : φ (generator K 1 (.inl 0))=g 0)
    (hg1 : φ (generator K 1 (.inr 0))=g 1)
    (scalar : ∀ c, φ (algebraMap K _ c)=scalarLetter K c) (v : Affine K) :
    ∃ w : CoeffWord K, w.run id g=φ v := by
  let π := RingQuot.mkAlgHom K (freeWeylRelation (Matrix.J (Fin 1) K))
  obtain ⟨z,rfl⟩ := RingQuot.mkAlgHom_surjective K (freeWeylRelation (Matrix.J (Fin 1) K)) v
  change ∃ w, CoeffWord.run id g w=φ (π z)
  induction z using FreeAlgebra.induction K (PhaseVar 1) with
  | grade0 c => exact ⟨.scalar c,by rw [π.commutes,scalar]; rfl⟩
  | grade1 i =>
    rcases i with i|i <;> fin_cases i
    · exact ⟨.letter 0,hg0.symm⟩
    · exact ⟨.letter 1,hg1.symm⟩
  | add a b ha hb =>
    obtain ⟨a',aa⟩ := ha
    obtain ⟨b',bb⟩ := hb
    exact ⟨.add a' b',by simp [CoeffWord.run,aa,bb]⟩
  | mul a b ha hb =>
    obtain ⟨a',aa⟩ := ha
    obtain ⟨b',bb⟩ := hb
    exact ⟨.mul a' b',by simp [CoeffWord.run,aa,bb]⟩

end
end BirationalBridge

#print axioms BirationalBridge.presented_words
#print axioms BirationalBridge.CoeffWord.run_encode
