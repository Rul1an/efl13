module
public import EFL13.M29Three.A21
@[expose] public section
namespace EFLM29Three.V21_03
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A21
def a12 : List Nat := [4196,4200,4208,4227,4229,4230,4233,4234,4236,4241,4242,4244,4248,4257,4258,4260,4264,4272,4289,4290,4292,4296,4304,4320,4358,4362,4364,4370,4372,4376,4386,4388,4392,4400,4418,4420,4424,4432,4448,4482,4484,4488,4496,4512,4544,4620,4628,4632,4644,4648,4656,4676,4680,4688,4704,4740,4744,4752,4768,4800,4868,4872,4880,4896]
private def rs12 : List Entry := []
theorem c12 : Covered es (part o f a12 qs) := certify es classes accepted rs12 (by decide +kernel) (by decide +kernel)
def a13 : List Nat := [4928,4992,5123,5378,5888,6147,6149,6150,6153,6154,6156,6161,6162,6164,6168,6177,6178,6180,6184,6192,6209,6210,6212,6216,6224,6240,6273,6274,6276,6280,6288,6304,6336,6402,6404,6408,6416,6432,6464,6528,6660,6664,6672,6688,6720,6784,6912,7169,7170,7424,7680]
private def rs13 : List Entry := []
theorem c13 : Covered es (part o f a13 qs) := certify es classes accepted rs13 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V21_03
