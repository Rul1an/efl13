module
public import EFL13.M29Three.A05
@[expose] public section
namespace EFLM29Three.V05_05
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A05
def a20 : List Nat := [5129,5130,5132,5137,5138,5140,5144,5153,5154,5156,5160,5168,5185,5186,5188,5192,5200,5216,5249,5250,5252,5256,5264,5280,5312,5378,5380,5384,5392,5408,5440,5504,5888,6147,6149,6150,6153,6154,6156,6161,6162,6164,6168,6177,6178,6180,6184,6192,6209,6210,6212,6216,6224,6240,6273,6274,6276,6280,6288,6304,6336,6402,6404,6408]
private def rs20 : List Entry := []
theorem c20 : Covered es (part o f a20 qs) := certify es classes accepted rs20 (by decide +kernel) (by decide +kernel)
def a21 : List Nat := [6416,6432,6464,6528,6912,7169,7170,7172,7176,7184,7200,7232,7296,7424,7680]
private def rs21 : List Entry := []
theorem c21 : Covered es (part o f a21 qs) := certify es classes accepted rs21 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V05_05
