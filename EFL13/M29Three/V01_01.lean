module
public import EFL13.M29Three.A01
@[expose] public section
namespace EFLM29Three.V01_01
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A01
def a4 : List Nat := [3208,3216,3232,3264,3456,3585,3586,3588,3592,3600,3616,3648,3712,3840,4103,4107,4109,4110,4115,4117,4118,4121,4122,4124,4131,4133,4134,4137,4138,4140,4145,4146,4148,4152,4163,4165,4166,4169,4170,4172,4177,4178,4180,4184,4193,4194,4196,4200,4208,4236,4244,4248,4260,4264,4272,4292,4296,4304,4320,4611,4613,4614,4617,4618]
private def rs4 : List Entry := []
theorem c4 : Covered es (part o f a4 qs) := certify es classes accepted rs4 (by decide +kernel) (by decide +kernel)
def a5 : List Nat := [4620,4625,4626,4628,4632,4641,4642,4644,4648,4656,4673,4674,4676,4680,4688,4704,4740,4744,4752,4768,4800,4992,5123,5125,5126,5129,5130,5132,5137,5138,5140,5144,5153,5154,5156,5160,5168,5185,5186,5188,5192,5200,5216,5252,5256,5264,5280,5312,5504,5633,5634,5636,5640,5648,5664,5696,5760,5888,6147,6149,6150,6153,6154,6156]
private def rs5 : List Entry := []
theorem c5 : Covered es (part o f a5 qs) := certify es classes accepted rs5 (by decide +kernel) (by decide +kernel)
def a6 : List Nat := [6161,6162,6164,6168,6177,6178,6180,6184,6192,6209,6210,6212,6216,6224,6240,6276,6280,6288,6304,6336,6528,6657,6658,6660,6664,6672,6688,6720,6784,6912,7169,7170,7172,7176,7184,7200,7232,7296,7424,7680]
private def rs6 : List Entry := []
theorem c6 : Covered es (part o f a6 qs) := certify es classes accepted rs6 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V01_01
