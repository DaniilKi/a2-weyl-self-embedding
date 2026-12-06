import DescentOriginalCubicExclusion
import DescentStandardEndpointAudit
import PhysicalPairModel
import SamePairPrime
import SamePairFrobenius
import SamePairCentreImage
import PolynomialRowObstruction
import DoubleSubstitutionFormula

namespace CubicDescentAssembly
open CubicComponentBalance CubicComponentBalance.Chart
attribute [-instance] positionFieldComm

/-- Downstream restatement from the original position, twist and regular
unit pair. The only extra input is the exact rational cover degree. -/
theorem rational_cubic_twisted_field_exclusion (u h : positionField) (P Q : longitudinal)
    (unit : Q*P-P*Q=1)
    (degree : max (positionLineEquiv u).num.natDegree (positionLineEquiv u).denom.natDegree=3) :
    generatedOverParameter u (twistedMomentum u h) ≠
      generatedOverParameter (embedChart P) (embedChart Q) :=
  original_cubic_no_regeneration u h P Q unit degree

#print axioms BirationalBridge.physical_pair_spreads
#print axioms BirationalBridge.same_pair_good_prime
#print axioms BirationalBridge.GoodPairPrime.centre_automorphism
#print axioms BirationalBridge.GoodPairPrime.no_polynomial_rows_at_double
#print axioms BirationalBridge.ramifiedSubstitution_double_row
#print axioms CubicDescentAssembly.geometric_marked_physical_pair
#print axioms CubicDescentAssembly.PhysicalDouble.polynomial_certificate_iff
#print axioms CubicDescentAssembly.marked_pair_polynomial_source_rows
#print axioms CubicDescentAssembly.PhysicalDouble.marked_polynomial_certificates
#print axioms CubicDescentAssembly.PhysicalDouble.common_prime_excludes_certificates
#print axioms original_cubic_no_regeneration
#print axioms rational_cubic_twisted_field_exclusion
end CubicDescentAssembly
