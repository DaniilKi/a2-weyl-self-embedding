import SamePairPrime
import StandardPrimeCentre

namespace BirationalBridge
open AlgebraicAnalysis AlgebraicAnalysis.Weyl OreDivision OreAssociativity Polynomial MvPolynomial
noncomputable section
universe u
attribute [local instance] GoodPairPrime.field GoodPairPrime.algClosed GoodPairPrime.char
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

local instance normalScalars : Algebra R (IntegralWeyl R) :=
  Weyl.Ore.ScalarAlgebra.normalOreAlgebra (polyDeriv R) (fun _ => derivative_C)

private theorem mapScalars (f : S →+* T) (c : S) :
    changeCoeffs f (scalarLetter S c)=scalarLetter T (f c) := by
  simp [changeCoeffs,scalarLetter]

private theorem mapLetters (f : S →+* T) (j : Fin 2) :
    changeCoeffs f (ordinaryLetters S j)=ordinaryLetters T j := by
  fin_cases j <;> simp [changeCoeffs,ordinaryLetters]

private theorem standard_bracket (R : Type*) [CommRing R] :
    ordinaryLetters R 1 * ordinaryLetters R 0-ordinaryLetters R 0 * ordinaryLetters R 1=1 := by
  change normalVariable _*normalCoefficient _ Polynomial.X-normalCoefficient _ Polynomial.X*normalVariable _=1
  rw [normalVariable_mul_coefficient, add_sub_cancel_left]
  change normalCoefficient _ (derivative Polynomial.X)=1
  rw [derivative_X,map_one]

private theorem generated_commute {w : IntegralWeyl R} (h0 : Commute w (ordinaryLetters R 0))
    (h1 : Commute w (ordinaryLetters R 1)) (a : IntegralWeyl R) : Commute w a := by
  have poly (q : R[X]) : Commute w (normalCoefficient (polyDeriv R) q) := by
    induction q using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow]
      have sc : Commute w (algebraMap R _ c) := (Algebra.commutes c w).symm
      exact sc.mul_right (h0.pow_right n)
  obtain ⟨q,rfl⟩ := normalForm_surjective (polyDeriv R) a
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [normalForm_add]; exact ha.add_right hb
  | monomial n c => rw [normalForm_monomial]; exact (poly c).mul_right (h1.pow_right n)

theorem standardCentre_central (p : ℕ) [Fact p.Prime] [CharP R p]
    (a : MvPolynomial (Fin 2) R) (w : IntegralWeyl R) : Commute (standardCentre R p a) w := by
  have zz : (p:IntegralWeyl R)=0 := by
    simpa only [map_natCast,map_zero] using congrArg (scalarLetter R) (CharP.cast_eq_zero R p)
  have pow (b x : IntegralWeyl R) (rel : b*x-x*b=1) : Commute b (x^p) := by
    have he : p-1+1=p := by have := (Fact.out : p.Prime).pos; omega
    have h := OreAmbient.commutator_pow_succ b x rel (p-1)
    rw [he,nsmul_eq_mul,zz,zero_mul] at h
    exact sub_eq_zero.mp h
  let z := ordinaryLetters R 0
  let d := ordinaryLetters R 1
  have pz : Commute d (z^p) := pow d z (standard_bracket R)
  have pd : Commute (d^p) z := by
    have u := (pow (-z) d (by rw [← standard_bracket R]; change (-z)*d-d*(-z)=d*z-z*d; noncomm_ring)).symm.neg_right
    simpa using u
  have letters (j : Fin 2) : Commute (ordinaryLetters R j ^p) w := by
    fin_cases j
    · exact generated_commute ((Commute.refl z).pow_left p) pz.symm w
    · exact generated_commute pd ((Commute.refl d).pow_left p) w
  induction a using MvPolynomial.induction_on with
  | C c => rw [standardCentre_coeff]; exact Algebra.commutes c w
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | mul_X a j h => rw [map_mul,standardCentre_coord]; exact h.mul_left (letters j)

theorem standardCentre_base_change (p : ℕ) [CharP S p] [CharP T p] (f : S →+* T)
    (z : MvPolynomial (Fin 2) S) :
    changeCoeffs f (standardCentre S p z)=standardCentre T p (MvPolynomial.map f z) := by
  induction z using MvPolynomial.induction_on with
  | C a => rw [standardCentre_coeff,MvPolynomial.map_C,standardCentre_coeff,mapScalars]
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a j ha => simp only [map_mul,ha,standardCentre_coord,map_pow,mapLetters,MvPolynomial.map_X]

private def coefficientWord {n : ℕ} (c : Fin n → R) : MarkedWords n →ₐ[ℤ] TwoWords R :=
  FreeAlgebra.lift ℤ (Sum.elim (FreeAlgebra.ι R) (fun j => algebraMap R _ (c j)))

private theorem evaluateCoefficientWord {n : ℕ} (c : Fin n → R) (g : Fin 2 → IntegralWeyl R) (w : MarkedWords n) :
    FreeAlgebra.lift R g (coefficientWord c w)=operatorEval c g w := by
  have eq : (FreeAlgebra.lift R g).toRingHom.toIntAlgHom.comp (coefficientWord c)=operatorEval c g := by
    apply FreeAlgebra.hom_ext
    funext j
    change FreeAlgebra.lift R g (coefficientWord c (FreeAlgebra.ι ℤ j))=
      operatorEval c g (FreeAlgebra.ι ℤ j)
    rcases j with i|i <;> simp [coefficientWord,operatorEval] <;> rfl
  exact DFunLike.congr_fun eq w

private theorem currentCentreWords (m : AffineWordData) (c : Fin m.n → R) (ret : m.Retained c)
    (p : ℕ) [Fact p.Prime] [CharP R p] (j : Fin 2) :
    ∃ q : TwoWords R, FreeAlgebra.lift R (fun l => ordinaryLetters R l^p) q=(m.pair c j)^p := by
  apply ordinary_centre_outputs p (m.pair c) ret.unit (fun j => coefficientWord c (m.num j))
    (fun j => coefficientWord c (m.den j)) _ _ _ _ rfl rfl j
  · rw [evaluateCoefficientWord,evaluateCoefficientWord]; exact ret.inverseWord 0
  · rw [evaluateCoefficientWord,evaluateCoefficientWord]; exact ret.inverseWord 1
  · intro v; rw [evaluateCoefficientWord]; exact ret.regular v

private theorem bracket_map (f : S →+* T) (a b : MvPolynomial (Fin 2) S) :
    MvPolynomial.map f (planeBracket a b)=planeBracket (MvPolynomial.map f a) (MvPolynomial.map f b) := by
  simp only [planeBracket,map_mul,map_sub,MvPolynomial.pderiv_map]

/-- The same pair over the square and ordinary coefficient quotients
produces actual central polynomials with Jacobian exactly one. -/
theorem retained_square_jacobian (m : AffineWordData) (p : ℕ) [Fact p.Prime] [CharP T p]
    (π : S →+* T) (sur : Function.Surjective π) (c : Fin m.n → S)
    (retS : m.Retained c) (retT : m.Retained (fun j => π (c j)))
    (sq : (p:IntegralWeyl S)^2=0)
    (ker : ∀ w, changeCoeffs π w=0 → ∃ v, w=(p:IntegralWeyl S)*v)
    (ann : ∀ w, (p:IntegralWeyl S)*w=0 → changeCoeffs π w=0) :
    ∃ F : Fin 2 → MvPolynomial (Fin 2) T,
      (∀ j, standardCentre T p (F j)=(m.pair (fun l => π (c l)) j)^p) ∧ planeBracket (F 0) (F 1)=1 := by
  let z (l : Fin 2) := ordinaryLetters S l^p
  let z' (l : Fin 2) := ordinaryLetters T l^p
  have mapz (l : Fin 2) : changeCoeffs π (z l)=z' l := by simp [z,z',mapLetters]
  choose a qa using currentCentreWords m _ retT p
  choose b hb using fun j => lift_coefficient_word π sur (changeCoeffs π) (mapScalars π) z z' mapz (a j)
  let : Algebra S (IntegralWeyl T) := ((scalarLetter T).comp π).toAlgebra'
    (fun c w => Algebra.commutes (π c) w)
  let red : IntegralWeyl S →ₐ[S] IntegralWeyl T := { changeCoeffs π with commutes' := mapScalars π }
  let emb : MvPolynomial (Fin 2) S →ₐ[S] IntegralWeyl T :=
    { (standardCentre T p).comp (MvPolynomial.map π) with
      commutes' s := by change standardCentre T p (MvPolynomial.map π (MvPolynomial.C s))=_
                        rw [MvPolynomial.map_C,standardCentre_coeff]; rfl }
  have coord (j : Fin 2) : red (z j)=emb (MvPolynomial.X j) := by
    change changeCoeffs π (z j)=standardCentre T p (MvPolynomial.map π (MvPolynomial.X j))
    rw [mapz,MvPolynomial.map_X,standardCentre_coord]
  have compat : red.comp (FreeAlgebra.lift S z)=emb.comp (symbolMap S) := by
    apply FreeAlgebra.hom_ext
    funext j
    simpa [symbolMap] using coord j
  have row (j : Fin 2) : red ((m.pair c j)^p)=(m.pair (fun l => π (c l)) j)^p := by
    change changeCoeffs π ((evalWords c (m.rows j))^p)=_
    rw [map_pow,eval_base_change]; rfl
  have out (j : Fin 2) : red (FreeAlgebra.lift S z (b j))=red ((m.pair c j)^p) :=
    (hb j).trans ((qa j).trans (row j).symm)
  let F := fun j => MvPolynomial.map π (symbolMap S (b j))
  refine ⟨F, fun j => (DFunLike.congr_fun compat (b j)).symm.trans ((out j).trans (row j)),?_⟩
  have jac := lifted_pair_jacobian p sq red ker ann emb (fun a => standardCentre_central p _)
    (ordinaryLetters S 0) (ordinaryLetters S 1) (m.pair c 0) (m.pair c 1)
    (standard_bracket S) retS.unit z rfl rfl coord (b 0) (b 1) (out 0) (out 1)
  apply standardCentre_injective p (Fact.out : p.Prime).pos
  rw [map_one]
  change standardCentre T p (MvPolynomial.map π (planeBracket _ _))=1 at jac
  rwa [bracket_map] at jac

/-- The two reduced Frobenius polynomials and their unit Jacobian are
computed at the actual selected geometric point of the same-pair packet. -/
theorem GoodPairPrime.geometric_coordinates {R : Type u} [CommRing R] {m : AffineWordData}
    {c : Fin m.n → R} {N : ℕ} {s : R} (G : GoodPairPrime R m c N s) :
    ∃ F : Fin 2 → MvPolynomial (Fin 2) G.k,
      (∀ j, standardCentre G.k G.p (F j)=(m.pair (fun l => G.point (c l)) j)^G.p) ∧
      planeBracket (F 0) (F 1)=1 := by
  let J : Ideal R := Ideal.span {(G.p:R)}
  let I : Ideal R := Ideal.span {(G.p:R)^2}
  let : Fact G.p.Prime := ⟨G.prime⟩
  let : Nontrivial (ModP R G.p) := G.bar.domain_nontrivial
  let : CharP (ModP R G.p) G.p := (CharP.charP_iff_prime_eq_zero G.prime).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk J)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  have onto : Function.Surjective G.squareMap := by
    intro t
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨_,G.reduction_eq r⟩
  let v := fun j => Ideal.Quotient.mk I (c j)
  have red : (fun j => G.squareMap (v j)) = (fun j => Ideal.Quotient.mk J (c j)) :=
    funext (fun _ => G.reduction_eq _)
  have rt : m.Retained (fun j => G.squareMap (v j)) := red ▸ G.modP
  obtain ⟨F,values,jac⟩ := retained_square_jacobian m G.p G.squareMap onto v G.modSquare rt
    G.square_zero G.kernel G.annihilator
  refine ⟨fun j => MvPolynomial.map G.bar (F j),fun j => ?_,?_⟩
  · rw [← standardCentre_base_change,values,map_pow]
    change changeCoeffs G.bar (evalWords _ (m.rows j))^G.p=_
    rw [eval_base_change]
    have h : (fun j => G.bar (G.squareMap (v j))) = (fun j => G.point (c j)) :=
      funext (fun j => (congrArg G.bar (G.reduction_eq _)).trans (G.point_eq _))
    rw [h]; rfl
  · rw [← bracket_map,jac,map_one]

end
end BirationalBridge

#print axioms BirationalBridge.retained_square_jacobian
#print axioms BirationalBridge.GoodPairPrime.geometric_coordinates
