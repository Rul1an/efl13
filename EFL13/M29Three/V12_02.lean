module
public import EFL13.M29Three.A12
@[expose] public section
namespace EFLM29Three.V12_02
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A12
def a8 : List Nat := [4194,4196,4200,4208,4230,4234,4236,4242,4244,4248,4258,4260,4264,4272,4290,4292,4296,4304,4320,4361,4369,4376,4385,4392,4400,4417,4424,4432,4448,4488,4496,4512,4544,4865,4992,5123,5125,5126,5129,5130,5132,5137,5138,5140,5144,5153,5154,5156,5160,5168,5185,5186,5188,5192,5200,5216,5250,5252,5256,5264,5280,5312,5377,5384]
private def rs8 : List Entry := []
theorem c8 : Covered es (part o f a8 qs) := certify es classes accepted rs8 (by decide +kernel) (by decide +kernel)
def a9 : List Nat := [5392,5408,5440,5504,5633,5760,5888,6147,6149,6150,6153,6154,6156,6161,6162,6164,6168,6177,6178,6180,6184,6192,6209,6210,6212,6216,6224,6240,6274,6276,6280,6288,6304,6336,6401,6408,6416,6432,6464,6528,6657,6784,6912,7169,7170,7172,7176,7184,7200,7232,7296,7424,7680]
private def rs9 : List Entry := []
theorem c9 : Covered es (part o f a9 qs) := certify es classes accepted rs9 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V12_02
