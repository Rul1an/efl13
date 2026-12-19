module
public import EFL13.M29Three.A19
@[expose] public section
namespace EFLM29Three.V19_05
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A19
def a20 : List Nat := [4680,4688,4704,4744,4752,4768,4800,4872,4880,4896,4928,4992,5123,5125,5126,6147,6149,6150,6153,6154,6156,6161,6162,6164,6168,6177,6178,6180,6184,6192,6209,6210,6212,6216,6224,6240,6273,6274,6276,6280,6288,6304,6336,6401,6402,6404,6408,6416,6432,6464,6528,6664,6672,6688,6720,6784,6912,7169,7170,7172,7680]
private def rs20 : List Entry := []
theorem c20 : Covered es (part o f a20 qs) := certify es classes accepted rs20 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V19_05
