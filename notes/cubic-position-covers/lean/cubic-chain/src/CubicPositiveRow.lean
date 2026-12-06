import CubicTargetFunction

namespace CubicComponentBalance.Chart
noncomputable section
attribute [-instance] positionFieldComm

private theorem constant_row_value (L : longitudinal) (u h : positionField)
    (row : Polynomial (targetPositions u)) (zero : row.natDegree = 0)
    (rep : embedChart L = ∑ i ∈ Finset.range (row.natDegree+1),
      (row.coeff i : Ambient)*(twistedMomentum u h)^i) :
    embedChart L = (row.coeff 0 : Ambient) := by
  simpa only [zero, Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one] using rep

/-- A global Weyl pair in the twisted field supplies a nonzero operator
with a target expression of strictly positive order. -/
theorem positive_row_of_unit_pair (u h : positionField) (hn : positionDerivative u ≠ 0)
    (P Q : longitudinal) (unit : Q*P-P*Q=1)
    (p : embedChart P ∈ generatedOverParameter u (twistedMomentum u h))
    (q : embedChart Q ∈ generatedOverParameter u (twistedMomentum u h)) :
    ∃ (L : longitudinal) (row : Polynomial (targetPositions u)), L ≠ 0 ∧ 0 < row.natDegree ∧
      embedChart L ∈ generatedOverParameter u (twistedMomentum u h) ∧
      embedChart L = ∑ i ∈ Finset.range (row.natDegree+1), (row.coeff i : Ambient)*(twistedMomentum u h)^i := by
  obtain ⟨A,repA⟩ := regular_twisted_expression P u.property h.property hn p
  obtain ⟨B,repB⟩ := regular_twisted_expression Q u.property h.property hn q
  have mapped : embedChart Q * embedChart P - embedChart P * embedChart Q = 1 := by
    apply sub_eq_iff_eq_add.mpr
    simpa only [embedChart.map_add,embedChart.map_mul,embedChart.map_one] using
      congrArg embedChart (sub_eq_iff_eq_add.mp unit)
  by_cases az : A.natDegree = 0
  · by_cases bz : B.natDegree = 0
    · have a := constant_row_value P u h A az repA
      have b := constant_row_value Q u h B bz repB
      have com := (positions_commute (targetPositions_le u.property (B.coeff 0).property)
        (targetPositions_le u.property (A.coeff 0).property)).eq
      rw [a,b,com,sub_self] at mapped
      exact (zero_ne_one mapped).elim
    · exact ⟨Q,B,fun z => by simpa [z] using mapped,Nat.pos_of_ne_zero bz,q,repB⟩
  · exact ⟨P,A,fun z => by simpa [z] using mapped,Nat.pos_of_ne_zero az,p,repA⟩

end
end CubicComponentBalance.Chart
