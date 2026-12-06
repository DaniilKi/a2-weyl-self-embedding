import PhysicalPairModel
import CentreSupport

namespace BirationalBridge
open Polynomial AlgebraicAnalysis AlgebraicAnalysis.OreAssociativity AlgebraicAnalysis.Weyl
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open CubicRamification CubicScaledOre CubicDescentAssembly
noncomputable section
universe u

abbrev ModP (R : Type u) [CommRing R] (p : ℕ) := R ⧸ Ideal.span {(p:R)}
abbrev ModSquare (R : Type u) [CommRing R] (p : ℕ) := R ⧸ Ideal.span {(p:R)^2}

/-- The ordinary mod-p and mod-p² coefficient layers are kept distinct from
the geometric point. Every ring here carries the same marked pair. -/
structure GoodPairPrime (R : Type u) [CommRing R] (m : AffineWordData) (c : Fin m.n → R)
    (N : ℕ) (guard : R) where
  k : Type u
  [field : Field k]
  [algClosed : IsAlgClosed k]
  p : ℕ
  [char : CharP k p]
  prime : p.Prime
  large : N<p
  point : R →+* k
  survives : point guard≠0
  bar : ModP R p →+* k
  squareMap : ModSquare R p →+* ModP R p
  point_eq : ∀ r, bar (Ideal.Quotient.mk _ r)=point r
  reduction_eq : ∀ r, squareMap (Ideal.Quotient.mk _ r)=Ideal.Quotient.mk _ r
  square_zero : (p:IntegralWeyl (ModSquare R p))^2=0
  kernel : ∀ w, changeCoeffs squareMap w=0 → ∃ v, w=(p:IntegralWeyl (ModSquare R p))*v
  annihilator : ∀ w, (p:IntegralWeyl (ModSquare R p))*w=0 → changeCoeffs squareMap w=0
  modSquare : m.Retained (fun j => Ideal.Quotient.mk (Ideal.span {(p:R)^2}) (c j))
  modP : m.Retained (fun j => Ideal.Quotient.mk (Ideal.span {(p:R)}) (c j))
  geometric : m.Retained (fun j => point (c j))

/-- Select the prime after adjoining any chart data. Every nonzero guard
in that enlarged coefficient domain survives along with the inverse words. -/
theorem same_pair_good_prime {K : Type u} [Field K] {g : Fin 2 → IntegralWeyl K} (M : SamePairModel g)
    (R : Type u) [CommRing R] [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R]
    (i : M.A →+* R) (s : R) (live : s≠0) (N : ℕ) :
    Nonempty (GoodPairPrime R M.words (fun j => i (M.coeff j)) N s) := by
  obtain ⟨k,fld,ac,p,pc,pr,large,point,hs⟩ := geometric_good_prime R s live N
  let J : Ideal R := Ideal.span {(p:R)}
  let I : Ideal R := Ideal.span {(p:R)^2}
  have killed : J≤RingHom.ker point := (Ideal.span_singleton_le_iff_mem _).mpr
    (show point (p:R)=0 by rw [map_natCast,CharP.cast_eq_zero k p])
  let bar := Ideal.Quotient.lift J point killed
  obtain ⟨sq,comm,square,ker,ann⟩ := square_reduction R p pr.ne_zero
  let : Nontrivial (ModP R p) := bar.domain_nontrivial
  let : Nontrivial (ModSquare R p) := (bar.comp sq).domain_nontrivial
  exact ⟨⟨k,p,pr,large,point,hs,bar,sq,fun _ => rfl,comm,square,ker,ann,
    M.retained ((Ideal.Quotient.mk I).comp i),M.retained ((Ideal.Quotient.mk J).comp i),
    M.retained (point.comp i)⟩⟩

attribute [-instance] positionFieldComm

/-- The specialization with a shared large prime and a mod-p² lift starts
from the actual regenerated cubic; the retained source equations identify
the characteristic-zero pair used in the reduction. -/
theorem cubic_physical_same_prime (u h : positionField) (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (eqn : generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q))
    (N : ℕ) :
    let K := AlgebraicClosure BaseLine
    let r := algebraMap BaseLine K RatFunc.X
    ∃ (b : Option BaseLine) (p q : K[X][X]) (F : RatFunc K) (θ : Polynomial (WeylAlg ℚ 1) →+* LocalDivision K 0),
      (let z := missingTargetChart u b
       generatedOverParameter z (twistedMomentum z h)=generatedOverParameter (embedChart P) (embedChart Q) ∧
       max (positionLineEquiv z).num.natDegree (positionLineEquiv z).denom.natDegree=3) ∧
      θ X=seriesEmbedding 0 (PowerSeries.C r) ∧
      θ (C (generator ℚ 1 (.inl 0)))=affineRowAt 0 p ∧ θ (C (generator ℚ 1 (.inr 0)))=affineRowAt 0 q ∧
      wordRightFraction θ (localCoordinate K 0) ∧ wordRightFraction θ (localDerivative K 0+finiteScalar 0 0 F) ∧
      ∃ M : SamePairModel ![normalForm (polyDeriv K) p,normalForm (polyDeriv K) q],
        Nonempty (GoodPairPrime M.A M.words M.coeff N 1) := by
  intro K r
  obtain ⟨b,p,q,F,θ,z,par,left,right,fx,fd,⟨M⟩⟩ := cubic_physical_pair_spreads u h P Q unit degree eqn
  let := M.finiteType
  exact ⟨b,p,q,F,θ,z,par,left,right,fx,fd,M,same_pair_good_prime M M.A (RingHom.id _) 1 one_ne_zero N⟩

end
end BirationalBridge

#print axioms BirationalBridge.same_pair_good_prime
#print axioms BirationalBridge.cubic_physical_same_prime
