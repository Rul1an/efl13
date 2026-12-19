module
public import EFL13.M29Three.A27
@[expose] public section
namespace EFLM29Three.V27_08
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A27
def a32 : List Nat := [5648,5664,5696,5760,5888,6147,6149,6150,6658,6660,7169,7680]
private def rs32 : List Entry := []
theorem c32 : Covered es (part o f a32 qs) := certify es classes accepted rs32 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V27_08
