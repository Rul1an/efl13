module
public import EFL13.M29Three.A07
@[expose] public section
namespace EFLM29Three.V07_03
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A07
def a12 : List Nat := [7184,7200,7232,7296,7424,7680]
private def rs12 : List Entry := []
theorem c12 : Covered es (part o f a12 qs) := certify es classes accepted rs12 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V07_03
