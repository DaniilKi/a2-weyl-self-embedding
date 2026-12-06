import OnePrimeDescent
import WeylCentreWitness

namespace BirationalBridge
open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.OreDivision
open AlgebraicAnalysis.OreAssociativity Polynomial
noncomputable section
variable {K R L D : Type*} [Field K] [IsAlgClosed K] [CommRing R] [Field L] [DivisionRing D]

/-- Modular centre analogue of the desired membership implication. Every
ambient polynomial central coordinate in the Weyl division image has a
polynomial preimage under the two-generator centre map. -/
theorem polynomial_centre_member (p : ℕ) [Fact p.Prime] [CharP D p]
    (φ : Affine K →+* D) (u d : D)
    (hu : φ (generator K 1 (.inl 0)) = u) (hd : φ (generator K 1 (.inr 0)) = d)
    (br : d*u-u*d=1) (emb : Plane K →+* D) (faith : Function.Injective emb)
    (central : ∀ a y, Commute (emb a) y)
    (f : Plane K →ₐ[K] Plane K)
    (jacUnit : IsUnit (jac (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1))))
    (coef : ∀ c : K, emb (f (MvPolynomial.C c)) = φ (algebraMap K _ c))
    (frobU : emb (f (MvPolynomial.X 0)) = u^p) (frobD : emb (f (MvPolynomial.X 1)) = d^p)
    (z : Plane K) (member : emb z ∈ Subfield.closure (Set.range φ)) : z ∈ f.range := by
  obtain ⟨a,v,vn,eqn⟩ := centre_fraction_of_weyl_closure p φ u d hu hd br
    (emb.comp f.toRingHom) coef frobU frobD (fun a => central _ _) (fun a => central _ _)
    (emb z) (central _ _) (central _ _) member
  apply keller_plane_mem f (keller_plane_injective f jacUnit) jacUnit z
  refine ⟨a,v,fun e => vn (by simp [e]),faith ?_⟩
  rw [mul_comm,map_mul]
  exact eqn.symm

/-- The short one-prime obstruction starts with membership of the ordinary
translated momentum in the division closure of the represented Weyl pair.
No commutative birationality or rational inverse on the centre is assumed. -/
theorem one_prime_no_momentum_fraction (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p] [CharP D p]
    (δ : OreDivisionDerivation R) (Δ : OreDivisionDerivation L) (i : R →+* L)
    (compat : ∀ a, i (δ a) = Δ (i a)) (inj : Function.Injective i)
    {b : R} (bn : b≠0) (bad : ¬ IsUnit b) (g : L)
    (φ : Affine K →+* D) (u d : D)
    (hu : φ (generator K 1 (.inl 0)) = u) (hd : φ (generator K 1 (.inr 0)) = d)
    (br : d*u-u*d=1) (emb : Plane K →+* D) (faith : Function.Injective emb)
    (central : ∀ a y, Commute (emb a) y)
    (f : Plane K →ₐ[K] Plane K)
    (jacUnit : IsUnit (jac (f (MvPolynomial.X 0)) (f (MvPolynomial.X 1))))
    (coef : ∀ c : K, emb (f (MvPolynomial.C c)) = φ (algebraMap K _ c))
    (frobU : emb (f (MvPolynomial.X 0)) = u^p) (frobD : emb (f (MvPolynomial.X 1)) = d^p)
    (t : D) (tp : emb (MvPolynomial.X 1) = t^p)
    (chart : Plane K →+* NormalOre Δ)
    (mom : chart (MvPolynomial.X 1) = (normalForm Δ (monomial 1 (i b)⁻¹ + C g))^p)
    (scalar : ∀ c : K, chart (MvPolynomial.C c) ∈ (extendRegular δ Δ i compat).range)
    (rows : Fin 2 → NormalOre δ)
    (outputs : ∀ j, chart (f (MvPolynomial.X j)) = (extendRegular δ Δ i compat (rows j))^p) :
    t ∉ Subfield.closure (Set.range φ) := by
  intro member
  have memp : emb (MvPolynomial.X 1) ∈ Subfield.closure (Set.range φ) := tp ▸ Subfield.pow_mem _ member p
  obtain ⟨a,v,vn,eqn⟩ := centre_fraction_of_weyl_closure p φ u d hu hd br
    (emb.comp f.toRingHom) coef frobU frobD (fun a => central _ _) (fun a => central _ _)
    (emb (MvPolynomial.X 1)) (central _ _) (central _ _) memp
  apply ramification_excludes_centre_witness p δ Δ i compat inj bn bad g f
    (keller_plane_injective f jacUnit) jacUnit chart mom scalar rows outputs
  refine ⟨a,v,fun e => vn (by simp [e]),faith ?_⟩
  rw [mul_comm,map_mul]
  exact eqn.symm

end
end BirationalBridge

#print axioms BirationalBridge.one_prime_no_momentum_fraction
#print axioms BirationalBridge.polynomial_centre_member
