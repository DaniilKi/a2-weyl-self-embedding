import DividedBracket
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MvPolynomial.PDeriv

namespace BirationalBridge
open MvPolynomial
noncomputable section
variable {S A B : Type*} [CommRing S] [Ring A] [Ring B] [Algebra S A] [Algebra S B]

abbrev TwoWords (S : Type*) [CommRing S] := FreeAlgebra S (Fin 2)
abbrev symbolMap (S : Type*) [CommRing S] :
    TwoWords S →ₐ[S] MvPolynomial (Fin 2) S := FreeAlgebra.lift S X

def planeBracket (a b : MvPolynomial (Fin 2) S) :=
  pderiv 0 a * pderiv 1 b - pderiv 1 a * pderiv 0 b

/-- For arbitrary coefficient words in two lifted central letters, division
of their commutator recovers the ordinary plane Jacobian after reduction.
Only the bracket of the letters and their reduction are needed. -/
theorem divided_word_bracket (p : ℕ) (U : Fin 2 → A)
    (letter : U 0 * U 1 - U 1 * U 0 = (p : A))
    (π : A →ₐ[S] B) (emb : MvPolynomial (Fin 2) S →ₐ[S] B)
    (red : ∀ j, π (U j) = emb (X j)) (a b : TwoWords S) :
    ∃ w : A, (FreeAlgebra.lift S U a) * (FreeAlgebra.lift S U b) -
        (FreeAlgebra.lift S U b) * (FreeAlgebra.lift S U a) = (p : A)*w ∧
      π w = emb (planeBracket (symbolMap S a) (symbolMap S b)) := by
  let E := FreeAlgebra.lift S U
  let F := symbolMap S
  have compatible : π.comp E = emb.comp F := by
    apply FreeAlgebra.hom_ext
    funext j
    simpa [E,F,symbolMap] using red j
  have image (q : TwoWords S) : π (E q)=emb (F q) := DFunLike.congr_fun compatible q
  let P (a b : TwoWords S) := ∃ w : A,
    E a*E b-E b*E a=(p:A)*w ∧ π w=emb (planeBracket (F a) (F b))
  have flip {a b} (h : P a b) : P b a := by
    obtain ⟨r,hr,rr⟩ := h
    refine ⟨-r,by rw [mul_neg,← hr]; abel,?_⟩
    rw [map_neg,rr,← map_neg]
    apply congrArg emb
    unfold planeBracket
    ring
  have addR {a b c} (hb : P a b) (hc : P a c) : P a (b+c) := by
    obtain ⟨r,hr,rr⟩ := hb
    obtain ⟨s,hs,rs⟩ := hc
    refine ⟨r+s,by rw [mul_add,← hr,← hs,map_add]; noncomm_ring,?_⟩
    rw [map_add π,rr,rs,← map_add emb,map_add F]
    apply congrArg emb
    simp only [planeBracket,map_add]
    ring
  have mulR {a b c} (hb : P a b) (hc : P a c) : P a (b*c) := by
    obtain ⟨r,hr,rr⟩ := hb
    obtain ⟨s,hs,rs⟩ := hc
    refine ⟨r*E c+E b*s,?_,?_⟩
    · rw [map_mul E,mul_add,← mul_assoc (p:A) r,← hr,← mul_assoc (p:A) (E b),
        Nat.cast_comm p (E b),mul_assoc (E b) (p:A),← hs]
      noncomm_ring
    · rw [map_add π,map_mul π,map_mul π,rr,rs,image,image,
        ← map_mul emb,← map_mul emb,← map_add emb,map_mul F]
      apply congrArg emb
      simp only [planeBracket,pderiv_mul]
      ring
  have constL (c : S) (a : TwoWords S) : P (algebraMap S _ c) a := by
    refine ⟨0,?_,?_⟩
    · rw [E.commutes,Algebra.commutes,sub_self,mul_zero]
    · rw [F.commutes]
      change π 0=emb (planeBracket (C c) _)
      simp [planeBracket]
  have letters (i j : Fin 2) : P (FreeAlgebra.ι S i) (FreeAlgebra.ι S j) := by
    have negLetter : U 1*U 0 - U 0*U 1 = -(p:A) := by rw [← letter]; abel
    fin_cases i <;> fin_cases j
    · exact ⟨0,by simp [E],by simp [F,symbolMap,planeBracket]⟩
    · exact ⟨1,by simpa [E] using letter,by simp [F,symbolMap,planeBracket,pderiv_X]⟩
    · exact ⟨-1,by simpa [E] using negLetter,by simp [F,symbolMap,planeBracket,pderiv_X]⟩
    · exact ⟨0,by simp [E],by simp [F,symbolMap,planeBracket]⟩
  have leftLetter (i : Fin 2) (b : TwoWords S) : P (FreeAlgebra.ι S i) b :=
    FreeAlgebra.induction (R := S) (X := Fin 2) (motive := P (FreeAlgebra.ι S i))
      (fun c => flip (constL c _)) (letters i)
      (fun _ _ => mulR) (fun _ _ => addR) b
  exact flip (FreeAlgebra.induction (R := S) (X := Fin 2) (motive := P b)
    (fun c => flip (constL c b)) (fun j => flip (leftLetter j b))
    (fun _ _ => mulR) (fun _ _ => addR) a)

/-- A reduction modulo p from a p-squared model, with kernel pA and
annihilator of p contained in the kernel, forces the ordinary Jacobian
of the lifted Frobenius coordinates of any genuine Weyl pair to be one. -/
theorem lifted_pair_jacobian (p : ℕ) [Fact p.Prime] (square : (p:A)^2=0)
    (π : A →ₐ[S] B) (ker : ∀ v, π v=0 → ∃ r, v=(p:A)*r)
    (ann : ∀ v, (p:A)*v=0 → π v=0)
    (emb : MvPolynomial (Fin 2) S →ₐ[S] B) (central : ∀ a b, Commute (emb a) b)
    (x d u v : A) (source : d*x-x*d=1) (pair : v*u-u*v=1)
    (z : Fin 2 → A) (first : z 0=x^p) (second : z 1=d^p)
    (coord : ∀ j, π (z j)=emb (X j)) (a b : TwoWords S)
    (outA : π (FreeAlgebra.lift S z a)=π (u^p)) (outB : π (FreeAlgebra.lift S z b)=π (v^p)) :
    emb (planeBracket (symbolMap S a) (symbolMap S b))=1 := by
  let E := FreeAlgebra.lift S z
  let F := symbolMap S
  have compatible : π.comp E=emb.comp F := by
    apply FreeAlgebra.hom_ext
    funext j
    simpa [E,F,symbolMap] using coord j
  have image (w : TwoWords S) : π (E w)=emb (F w) := DFunLike.congr_fun compatible w
  have van {y : A} (hy : π y=0) : (p:A)*y=0 := by
    obtain ⟨r,rfl⟩ := ker y hy
    rw [← mul_assoc,← pow_two,square,zero_mul]
  have agree (m n l : A) (eq : π m=π n) (cen : ∀ y, Commute (π l) y) :
      m*l-l*m=n*l-l*n := by
    obtain ⟨r,hr⟩ := ker (m-n) (by rw [map_sub,eq,sub_self])
    have killed : (p:A)*(r*l-l*r)=0 := van (by
      rw [map_sub,map_mul,map_mul,(cen (π r)).eq,sub_self])
    calc m*l-l*m = n*l-l*n+(p:A)*(r*l-l*r) := by
           rw [sub_eq_iff_eq_add.mp hr,mul_sub,← mul_assoc,← mul_assoc,Nat.cast_comm p l]
           noncomm_ring
         _ = _ := by rw [killed,add_zero]
  have cc (w : TwoWords S) (y : B) : Commute (π (E w)) y := image w ▸ central _ _
  have lc : ∀ y, Commute (π (u^p)) y := fun y => outA ▸ cc a y
  have right := agree (E b) (v^p) (u^p) outB lc
  have full : E a*E b-E b*E a=(p:A) := by
    rw [agree (E a) (u^p) (E b) outA (cc b)]
    calc u^p*E b-E b*u^p = -(E b*u^p-u^p*E b) := by abel
         _ = u^p*v^p-v^p*u^p := by rw [right]; abel
         _ = _ := bracket_powers_mod_square p square v u pair
  have zbr : z 0*z 1-z 1*z 0=(p:A) := by
    rw [first,second]; exact bracket_powers_mod_square p square d x source
  obtain ⟨w,hw,bar⟩ := divided_word_bracket p z zbr π emb coord a b
  change E a*E b-E b*E a=(p:A)*w at hw
  have final := ann (w-1) (by rw [mul_sub,mul_one,← hw,full,sub_self])
  rw [map_sub,map_one,bar,sub_eq_zero] at final
  exact final

end
end BirationalBridge

#print axioms BirationalBridge.divided_word_bracket
#print axioms BirationalBridge.lifted_pair_jacobian
