import DescentMarkedPrimeInput

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart CubicComponentBalance.Chart.SourceGerm
open Polynomial CubicRamification
noncomputable section
attribute [-instance] positionFieldComm

/-- Fix the geometric field and its actual coefficient embedding in the
statement retaining the same affine rows and the physical ramification. -/
theorem geometric_marked_physical_pair (u h : positionField) (P Q : longitudinal)
    (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3)
    (eqn : generatedOverParameter u (twistedMomentum u h)=generatedOverParameter (embedChart P) (embedChart Q)) :
    let K := AlgebraicClosure BaseLine
    let g := algebraMap BaseLine K
    Nonempty (MarkedPhysicalAffinePair g (g RatFunc.X) u h P Q) := by
  intro K g
  let f := (aeval (R := ℚ) (g RatFunc.X)).toRingHom
  let j := g.comp (algebraMap (Polynomial ℚ) BaseLine)
  have maps : f=j := by
    apply Polynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (Subsingleton.elim (f.comp C) (j.comp C)) a
    · simp [f,j,RatFunc.algebraMap_X]
  have hr : Transcendental ℚ (g RatFunc.X) := by
    apply transcendental_iff_injective.mpr
    change Function.Injective f
    rw [maps]
    exact g.injective.comp (RatFunc.algebraMap_injective ℚ)
  let l := baseValue (g RatFunc.X) hr
  have same : l=g := by
    apply IsFractionRing.ringHom_ext (A := Polynomial ℚ)
    suffices H : l.comp (algebraMap (Polynomial ℚ) BaseLine)=j by exact DFunLike.congr_fun H
    apply Polynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (Subsingleton.elim ((l.comp (algebraMap (Polynomial ℚ) BaseLine)).comp C) (j.comp C)) a
    · change l (algebraMap (Polynomial ℚ) BaseLine X)=g (algebraMap (Polynomial ℚ) BaseLine X)
      rw [RatFunc.algebraMap_X]
      exact baseValue_X _ _
  have out : Nonempty (MarkedPhysicalAffinePair l (g RatFunc.X) u h P Q) :=
    regenerative_marked_physical_pair hr u h P Q unit degree eqn
  rw [same] at out
  exact out

/-- An enlarged integral coefficient model only needs one guard to keep the
point physical, its value finite, its index two and its derivative zero simple.
This works in the residue field without specializing a power series. -/
theorem specialize_marked_double {R k : Type*} [CommRing R] [Field k] (i : R →+* k)
    (N D U V : Polynomial R) (a w : R)
    (factor : N-C w*D=(X-C a)^2*U)
    (deriv : N.derivative*D-N*D.derivative=(X-C a)*V)
    (guard : i (a*(D.eval a*U.eval a*V.eval a))≠0) :
    i a≠0 ∧ fibreValue (N.map i) (D.map i) (i a)=some (i w) ∧
    fibreIndex (N.map i) (D.map i) (i a)=2 ∧
    (branchPolynomial (N.map i) (D.map i)).rootMultiplicity (i a)=1 := by
  simp only [map_mul,mul_ne_zero_iff] at guard
  have dn : (D.map i).eval (i a)≠0 := by simpa only [eval_map_apply] using guard.2.1.1
  have un : (U.map i).eval (i a)≠0 := by simpa only [eval_map_apply] using guard.2.1.2
  have vn : (V.map i).eval (i a)≠0 := by simpa only [eval_map_apply] using guard.2.2
  have zeroU : U.map i≠0 := fun h => un (by rw [h,eval_zero])
  have zeroV : V.map i≠0 := fun h => vn (by rw [h,eval_zero])
  have fac : N.map i-C (i w)*D.map i=(X-C (i a))^2*U.map i := by
    simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X] using congrArg (Polynomial.map i) factor
  have wr : branchPolynomial (N.map i) (D.map i)=(X-C (i a))*V.map i := by
    simpa only [branchPolynomial,derivative_map,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X] using congrArg (Polynomial.map i) deriv
  have ev := congrArg (Polynomial.eval (i a)) fac
  simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,sub_self,zero_pow (by decide : 2≠0),zero_mul] at ev
  have value := (div_eq_iff dn).mpr (sub_eq_zero.mp ev)
  refine ⟨guard.1,by rw [fibreValue,ite_eq_right dn,value],?_,?_⟩
  · rw [fibreIndex,ite_eq_right dn,value,fac,mul_comm,rootMultiplicity_mul_X_sub_C_pow zeroU,rootMultiplicity_eq_zero un]
  · rw [wr,mul_comm,← pow_one (X-C (i a)),rootMultiplicity_mul_X_sub_C_pow zeroV,rootMultiplicity_eq_zero vn]

#print axioms geometric_marked_physical_pair
#print axioms specialize_marked_double
end
end CubicDescentAssembly
