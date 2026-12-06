import CubicMarkedCoordinate

namespace CubicComponentBalance
open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- Numerator of a finite point factor, or denominator for the factor at infinity,
in homogeneous coordinates [N:D]. -/
noncomputable def pointFactor (N D : K[X]) : Option K → K[X]
  | none => D
  | some t => N - C t * D

noncomputable def fibreProduct (N D : K[X]) (points : List (Option K)) : K[X] :=
  (points.map (pointFactor N D)).prod

theorem orders_of_simple_marks (N D : K[X]) (u v a : K)
    (du : D.eval u ≠ 0) (nv : N.eval v ≠ 0)
    (finite : fractionOrder u (N-C a*D) D = 1)
    (pole : fractionOrder v N D = -1) (t : Option K) :
    pointFactor N D t ≠ 0 ∧
    (pointFactor N D t).rootMultiplicity u = (if t = some a then 1 else 0) ∧
    (pointFactor N D t).rootMultiplicity v = (if t = none then 1 else 0) := by
  unfold fractionOrder at finite pole
  rw [rootMultiplicity_eq_zero (show ¬D.IsRoot u from du)] at finite
  rw [rootMultiplicity_eq_zero (show ¬N.IsRoot v from nv)] at pole
  have hm : (N-C a*D).rootMultiplicity u = 1 := by omega
  have hd : D.rootMultiplicity v = 1 := by omega
  have hnD : D ≠ 0 := fun h => du (by simp [h])
  have zeroD : D.eval v = 0 := (rootMultiplicity_pos hnD).mp (by omega)
  have hnM : N-C a*D ≠ 0 := by intro h; simp [h] at hm
  have zeroM : (N-C a*D).IsRoot u := (rootMultiplicity_pos hnM).mp (by omega)
  have res : N.eval u = a * D.eval u := by simpa [IsRoot, sub_eq_zero] using zeroM
  cases t with
  | none => simpa [pointFactor,rootMultiplicity_eq_zero (show ¬D.IsRoot u from du)] using And.intro hnD hd
  | some t =>
    have other : ¬ (N-C t*D).IsRoot v := by simpa [IsRoot,zeroD] using nv
    have nonzero : N-C t*D ≠ 0 := fun h => other (by simp [h,IsRoot])
    by_cases eq : t = a
    · subst t; simp [pointFactor,nonzero,hm,rootMultiplicity_eq_zero other]
    · have atU : ¬ (N-C t*D).IsRoot u := by
        simp only [IsRoot,eval_sub,eval_mul,eval_C,res,← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm eq)) du
      simp [pointFactor,nonzero,eq,rootMultiplicity_eq_zero other,rootMultiplicity_eq_zero atU]

theorem fibre_product_orders (N D : K[X]) (u v a : K)
    (du : D.eval u ≠ 0) (nv : N.eval v ≠ 0)
    (finite : fractionOrder u (N-C a*D) D = 1)
    (pole : fractionOrder v N D = -1) (points : List (Option K)) :
    fibreProduct N D points ≠ 0 ∧
    (fibreProduct N D points).rootMultiplicity u = points.count (some a) ∧
    (fibreProduct N D points).rootMultiplicity v = points.count none := by
  induction points with
  | nil => simp [fibreProduct]
  | cons t ts ih =>
    obtain ⟨nz,hu,hv⟩ := orders_of_simple_marks N D u v a du nv finite pole t
    change pointFactor N D t * fibreProduct N D ts ≠ 0 ∧ _
    have prod := mul_ne_zero nz ih.1
    refine ⟨prod, ?_⟩
    change (pointFactor N D t * fibreProduct N D ts).rootMultiplicity u = _ ∧
      (pointFactor N D t * fibreProduct N D ts).rootMultiplicity v = _
    simp only [rootMultiplicity_mul prod,hu,hv,ih.2.1,ih.2.2,List.count_cons]
    simp [beq_iff_eq, Nat.add_comm]

/-- Balancing a target parameter with a zero at the image of infinity forces
the finite mark into the same fibre, with the same multiplicity. -/
theorem balanced_target_multiplicities (N D : K[X]) (u v a : K)
    (du : D.eval u ≠ 0) (nv : N.eval v ≠ 0)
    (finite : fractionOrder u (N-C a*D) D = 1)
    (pole : fractionOrder v N D = -1) (zeros poles : List (Option K))
    (atInf : 0 < zeros.count none) (noPole : poles.count none = 0)
    (coprime : zeros.count (some a) = 0 ∨ poles.count (some a) = 0)
    (balance : fractionOrder u (fibreProduct N D zeros) (fibreProduct N D poles) =
      fractionOrder v (fibreProduct N D zeros) (fibreProduct N D poles)) :
    zeros.count (some a) = zeros.count none ∧ poles.count (some a) = 0 := by
  have H := fibre_product_orders N D u v a du nv finite pole zeros
  have G := fibre_product_orders N D u v a du nv finite pole poles
  unfold fractionOrder at balance
  rw [H.2.1,H.2.2,G.2.1,G.2.2,noPole] at balance
  omega

omit [Field K] in
/-- The marked fibre over infinity is either triple, or consists of a double and
a simple point. Its multiplicity at infinity occurs nowhere else in that fibre. -/
theorem exceptional_cubic_counts (a b : K) (points : List (Option K))
    (shape : points.Perm [none,none,none] ∨ points.Perm [none,none,some b] ∨
      points.Perm [none,some b,some b]) :
    points.count (some a) ≠ points.count none := by
  rcases shape with h | h | h <;> rw [h.count_eq,h.count_eq] <;>
    by_cases he : b = a <;> simp [he]

/-- For a generic marked coordinate s=x p(r)/(r d(r)), the exceptional
cubic fibres are incompatible with component balance for their target parameter. -/
theorem exceptional_cubic_unbalanced {k : Type*} [Field k] [CharZero k] [CharZero K]
    (f : k →+* K) (q : K) (generic : ∀ t, q ≠ f t) (p d : k[X])
    (hp : p.eval 0 ≠ 0) (hd : d.eval 0 ≠ 0) (b : K) (zeros poles : List (Option K))
    (shape : zeros.Perm [none,none,none] ∨ zeros.Perm [none,none,some b] ∨
      zeros.Perm [none,some b,some b]) (noPole : poles.count none = 0)
    (disjoint : zeros.Disjoint poles) :
    let N := (p.map f).comp (parameter q)
    let D := otherFactor q * (d.map f).comp (parameter q)
    fractionOrder 0 (fibreProduct N D zeros) (fibreProduct N D poles) ≠
      fractionOrder (2/(3*q)) (fibreProduct N D zeros) (fibreProduct N D poles) := by
  intro N D
  let a := p.eval 0 / (2*d.eval 0)
  let v := 2/(3*q)
  have hq : q ≠ 0 := by simpa using generic 0
  have hv : 3*q*v = 2 := by dsimp [v]; field_simp
  have denom : 2*d.eval 0 ≠ 0 := mul_ne_zero (by norm_num) hd
  have res : p.eval 0 = 2*a*d.eval 0 := by dsimp [a]; field_simp
  have unit (P : k[X]) (h : P.eval 0 ≠ 0) : (P.map f).eval 0 ≠ 0 := by
    have H := eval_map_apply (p := P) (f := f) 0
    simp only [map_zero] at H
    rw [H]; simpa using f.injective.ne_iff.mpr h
  have du : D.eval 0 ≠ 0 := by simpa [D,otherFactor,parameter,eval_comp] using
                                  mul_ne_zero (by norm_num : (2 : K) ≠ 0) (unit d hd)
  have nv : N.eval v ≠ 0 := by simpa [N,parameter,eval_comp,hv] using unit p hp
  have finite := simple_pole_mark f q generic p d a (div_ne_zero hp denom) hd res
  have pole := simple_pole_second q hq _ _ (unit p hp) (unit d hd)
  have atInf : 0 < zeros.count none := by
    rcases shape with h | h | h <;> rw [h.count_eq] <;> simp
  have cop : zeros.count (some (f a)) = 0 ∨ poles.count (some (f a)) = 0 := by
    by_cases h : some (f a) ∈ zeros
    · exact Or.inr (List.count_eq_zero.mpr (disjoint h))
    · exact Or.inl (List.count_eq_zero.mpr h)
  intro eqn
  exact exceptional_cubic_counts (f a) b zeros shape
    (balanced_target_multiplicities N D 0 v (f a) du nv finite pole zeros poles atInf noPole cop eqn).1

end CubicComponentBalance
