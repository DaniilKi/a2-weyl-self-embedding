import CubicPrincipalPullback
import CubicRamifiedCoordinate

namespace CubicRamification
open AlgebraicAnalysis AlgebraicAnalysis.OreDivision AlgebraicAnalysis.OreAssociativity
open PowerSeries CubicScaledOre CubicPrincipalCoefficient
noncomputable section
variable {K : Type*} [Field K]

def regularDerivative (K : Type*) [Field K] : OreDivisionDerivation (PowerSeries K) where
  toFun := derivative
  map_zero' := map_zero _
  map_add' := map_add _
  leibniz' a b := by rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring

/-- The old coordinate derivative in the new coordinate. The inverse substitution
supplies the reciprocal Jacobian as an ordinary power series. -/
def changedDerivative (m : ℕ) (S T : PowerSeries K) : LocalDivision K m :=
  seriesEmbedding m ((derivative S).subst T) * localDerivative K m

theorem changed_action (m : ℕ) (S T f : PowerSeries K) (ht : HasSubst T)
    (inv : S.subst T = X) :
    bracket (seriesEmbedding m (f.subst T)) (changedDerivative m S T) =
      seriesEmbedding m ((derivative f).subst T) := by
  let b := (derivative S).subst T
  let g := f.subst T
  have jac : b * derivative T = 1 := by
    rw [← derivative_subst ht,inv,derivative_X]
  have comm := ((Commute.all g b).map (seriesEmbedding m)).eq
  have act := localDerivative_on_series m g
  change localDerivative K m * seriesEmbedding m g - seriesEmbedding m g * localDerivative K m = _ at act
  change seriesEmbedding m b * localDerivative K m * seriesEmbedding m g -
    seriesEmbedding m g * (seriesEmbedding m b * localDerivative K m) = _
  rw [← mul_assoc (seriesEmbedding m g),comm,mul_assoc,mul_assoc,← mul_sub,act,← map_mul]
  apply congrArg (seriesEmbedding m)
  change b*derivative (f.subst T) = _
  rw [derivative_subst ht,mul_left_comm,jac,mul_one]

def coordinateTarget (m : ℕ) (S T : PowerSeries K) (ht : HasSubst T) (inv : S.subst T = X) :
    OreAmbient (PowerSeries K) (LocalDivision K m) (regularDerivative K) where
  embed := (seriesEmbedding m).comp ((substAlgHom (R := K) ht).toRingHom.copy (fun f => f.subst T) (coe_substAlgHom ht).symm)
  x := changedDerivative m S T
  relation f := by
    have h := changed_action m S T f ht inv
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

def transportRegular (m : ℕ) (S T : PowerSeries K) (ht : HasSubst T) (inv : S.subst T = X) :
    NormalOre (regularDerivative K) →+* LocalDivision K m :=
  oreLift _ (coordinateTarget m S T ht inv)

theorem transport_unit_pair (m : ℕ) (S T : PowerSeries K) (ht : HasSubst T) (inv : S.subst T = X)
    (P Q : NormalOre (regularDerivative K)) (unit : Q*P-P*Q=1) :
    let φ := transportRegular m S T ht inv
    φ Q*φ P-φ P*φ Q=1 := by
  intro φ
  rw [← φ.map_mul,← φ.map_mul,← φ.map_sub,unit,φ.map_one]

private def identityTarget (m : ℕ) : OreAmbient (PowerSeries K) (LocalDivision K m) (regularDerivative K) where
  embed := seriesEmbedding m
  x := localDerivative K m
  relation f := (sub_eq_iff_eq_add.mp (localDerivative_on_series m f)).trans (add_comm _ _)

def regularRealization (m : ℕ) :
    NormalOre (regularDerivative K) →+* LocalDivision K m := oreLift _ (identityTarget m)

theorem regularRealization_coeff (m : ℕ) (a : PowerSeries K) :
    regularRealization m (normalCoefficient _ a) = seriesEmbedding m a := oreLift_coefficient ..

theorem regularRealization_variable (m : ℕ) :
    regularRealization m (normalVariable (regularDerivative K)) = localDerivative K m := oreLift_variable ..

/-- A finite regular source operator stays finite and regular after changing
the parameter, including at a ramification point of the target coordinate. -/
theorem transported_regular_expression (m : ℕ) (S T : PowerSeries K) (ht : HasSubst T)
    (inv : S.subst T = X) (P : NormalOre (regularDerivative K)) :
    ∃ (a : ℕ → PowerSeries K) (j : ℕ), transportRegular m S T ht inv P = localOperator m a j := by
  let R := (regularRealization (K := K) m).range
  have coeff (a : PowerSeries K) : seriesEmbedding m a ∈ R :=
    ⟨normalCoefficient _ a,regularRealization_coeff m a⟩
  have d : localDerivative K m ∈ R := ⟨normalVariable _,regularRealization_variable m⟩
  obtain ⟨p,rfl⟩ := normalForm_surjective _ P
  have inside : transportRegular m S T ht inv (normalForm _ p) ∈ R := by
    unfold transportRegular
    rw [oreLift_normalForm,OreAmbient.eval,Polynomial.sum_over_range _ (by simp)]
    apply Subring.sum_mem
    intro i _
    exact R.mul_mem (coeff _) (R.pow_mem (R.mul_mem (coeff _) d) _)
  obtain ⟨op,he⟩ := inside
  obtain ⟨q,rfl⟩ := normalForm_surjective _ op
  refine ⟨q.coeff,q.natDegree,?_⟩
  rw [← he]
  unfold regularRealization localOperator
  rw [oreLift_normalForm,OreAmbient.eval,Polynomial.sum_over_range _ (by simp)]
  rfl

end
end CubicRamification
