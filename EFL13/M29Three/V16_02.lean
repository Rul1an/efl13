module
public import EFL13.M29Three.A16
@[expose] public section
namespace EFLM29Three.V16_02
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A16
def a8 : List Nat := [7200,7232,7296,7424,7680]
private def rs8 : List Entry := []
theorem c8 : Covered es (part o f a8 qs) := certify es classes accepted rs8 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V16_02
