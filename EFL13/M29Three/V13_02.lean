module
public import EFL13.M29Three.A13
@[expose] public section
namespace EFLM29Three.V13_02
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A13
def a8 : List Nat := [6153,6154,6156,6161,6162,6164,6168,6177,6178,6180,6184,6192,6209,6210,6212,6216,6224,6240,6274,6276,6280,6288,6304,6336,6401,6408,6416,6432,6464,6528,6658,6660,6912,7169,7170,7172,7176,7184,7200,7232,7296,7424,7680]
private def rs8 : List Entry := []
theorem c8 : Covered es (part o f a8 qs) := certify es classes accepted rs8 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V13_02
