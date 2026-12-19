module
public import EFL13.M29Three.A00
@[expose] public section
namespace EFLM29Three.V00_03
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A00
def a12 : List Nat := [4193,4194,4196,4200,4208,4230,4234,4236,4242,4244,4248,4258,4260,4264,4272,4290,4292,4296,4304,4320,4611,4613,4614,4617,4618,4620,4625,4626,4628,4632,4641,4642,4644,4648,4656,4673,4674,4676,4680,4688,4704,4738,4740,4744,4752,4768,4800,5123,5125,5126,5129,5130,5132,5137,5138,5140,5144,5153,5154,5156,5160,5168,5185,5186]
private def rs12 : List Entry := []
theorem c12 : Covered es (part o f a12 qs) := certify es classes accepted rs12 (by decide +kernel) (by decide +kernel)
def a13 : List Nat := [5188,5192,5200,5216,5250,5252,5256,5264,5280,5312,5633,5634,5636,5640,5648,5664,5696,5760,5888,6147,6149,6150,6153,6154,6156,6161,6162,6164,6168,6177,6178,6180,6184,6192,6209,6210,6212,6216,6224,6240,6274,6276,6280,6288,6304,6336,6657,6658,6660,6664,6672,6688,6720,6784,6912,7169,7170,7172,7176,7184,7200,7232,7296,7424]
private def rs13 : List Entry := []
theorem c13 : Covered es (part o f a13 qs) := certify es classes accepted rs13 (by decide +kernel) (by decide +kernel)
def a14 : List Nat := [7680]
private def rs14 : List Entry := []
theorem c14 : Covered es (part o f a14 qs) := certify es classes accepted rs14 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V00_03
