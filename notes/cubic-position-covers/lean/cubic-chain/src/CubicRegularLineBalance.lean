import CubicScalarFractionBalance
import CubicGenericLineOrders
import CubicMarkedFibres

namespace CubicComponentBalance.Chart
open AlgebraicAnalysis.Weyl Polynomial
noncomputable section

/-- Actual scalar fractions in the division ring of a regular pair have equal
generic-line orders, even after extending the coefficient field to split fibres. -/
theorem regular_pair_requires_line_balance {K : Type*} [Field K] (g : LineField →+* K)
    (P Q : longitudinal) (br : Q*P-P*Q = 1) (p d : A) (hp : p ≠ 0) (hd : d ≠ 0)
    (z : Ambient) (frac : embedChart (coefficient d)*z = embedChart (coefficient p))
    (mem : z ∈ generatedOverParameter (embedChart P) (embedChart Q)) :
    let S := (linePolynomial p).map g
    let T := (linePolynomial d).map g
    fractionOrder 0 S T = fractionOrder (2/(3*g lineQ)) S T := by
  intro S T
  obtain ⟨φ, _, hP, hQ⟩ := residue_pair_faithful ℚ (B := longitudinal) (AlgHom.id ℚ longitudinal) P Q br
  have incl : z ∈ Subfield.closure (Set.range (embedChart.comp (polynomialMap φ))) := by
    apply Subfield.closure_mono _ mem
    rintro v (rfl | rfl | rfl)
    · exact ⟨Polynomial.X, congrArg embedChart (Polynomial.eval₂_X ..)⟩
    · exact ⟨Polynomial.C (generator ℚ 1 (.inl 0)), congrArg embedChart
        ((Polynomial.eval₂_C ..).trans hP)⟩
    · exact ⟨Polynomial.C (generator ℚ 1 (.inr 0)), congrArg embedChart
        ((Polynomial.eval₂_C ..).trans hQ)⟩
  have h := scalar_fraction_balance φ p d hp hd z incl frac
  rw [line_x_order p hp,line_x_order d hd,line_y_order p hp,line_y_order d hd] at h
  have move (t : LineField) (F : Polynomial LineField) := Polynomial.eq_rootMultiplicity_map
      (p := F) g.injective t
  unfold fractionOrder
  simpa only [move (0 : LineField),move (2/(3*lineQ)),map_zero,map_div₀,map_ofNat,map_mul] using h

private def lineConstants : ℚ →+* LineField :=
  (algebraMap BasePolys LineField).comp MvPolynomial.C

private theorem generic_lineQ (t : ℚ) : lineQ ≠ lineConstants t := by
  intro h
  have eqn : (MvPolynomial.X (0 : Fin 1) : BasePolys) = MvPolynomial.C t :=
    IsFractionRing.injective BasePolys LineField h
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℚ))) eqn
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (1 : ℚ))) eqn
  simp only [MvPolynomial.eval_X,MvPolynomial.eval_C] at h0 h1
  linarith

/-- Exclusion in the actual ambient ring when a scalar target parameter has an
exceptional marked cubic numerator fibre. Cross multiplication allows arbitrary
presentations and clearing of denominators over the splitting field. -/
theorem exceptional_mark_excludes_regular_pair {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (g : LineField →+* K) (p d : Polynomial ℚ) (hp : p.eval 0 ≠ 0) (hd : d.eval 0 ≠ 0)
    (b : K) (zeros poles : List (Option K))
    (shape : zeros.Perm [none,none,none] ∨ zeros.Perm [none,none,some b] ∨
      zeros.Perm [none,some b,some b]) (noPole : poles.count none = 0)
    (disjoint : zeros.Disjoint poles) (S T : A) (hS : S ≠ 0) (hT : T ≠ 0)
    (z : Ambient) (frac : embedChart (coefficient T)*z = embedChart (coefficient S)) :
    let f := g.comp lineConstants
    let q := g lineQ
    let N := (p.map f).comp (parameter q)
    let D := otherFactor q * (d.map f).comp (parameter q)
    let U := fibreProduct N D zeros
    let V := fibreProduct N D poles
    V ≠ 0 → (linePolynomial S).map g * V = U*(linePolynomial T).map g →
    ∀ P Q : longitudinal, Q*P-P*Q = 1 → z ∉ generatedOverParameter (embedChart P) (embedChart Q) := by
  intro f q N D U V hV cross P Q br mem
  have nz (B : A) (h : B ≠ 0) : (linePolynomial B).map g ≠ 0 := by
    apply (Polynomial.map_ne_zero_iff g.injective).mpr
    apply (Polynomial.map_ne_zero_iff (IsFractionRing.injective BasePolys LineField)).mpr
    exact fun eqn => h (lineCoordinate.injective (eqn.trans lineCoordinate.map_zero.symm))
  have hU : U ≠ 0 := fun h => (mul_ne_zero (nz S hS) hV) (cross.trans (by rw [h,zero_mul]))
  have order (v : K) := fractionOrder_congr v (nz S hS) (nz T hT) hU hV cross
  have balance := regular_pair_requires_line_balance g P Q br S T hS hT z frac mem
  have generic (t : ℚ) : q ≠ f t := fun eqn => generic_lineQ t (g.injective eqn)
  exact exceptional_cubic_unbalanced f q generic p d hp hd b zeros poles shape noPole disjoint
    ((order 0).symm.trans (balance.trans (order _)))

end
end CubicComponentBalance.Chart
