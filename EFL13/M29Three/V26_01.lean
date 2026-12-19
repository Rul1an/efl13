module
public import EFL13.M29Three.A26
@[expose] public section
namespace EFLM29Three.V26_01
open EFLM29Three.Check EFLM29Three.Geometry
open EFLM30Two.Transport (Sol)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open EFLM29Three.A26
def a4 : List Nat := [1824,1856,1920,4103,4107,4109,4110,4115,4117,4118,4121,4122,4124,4131,4133,4134,4137,4138,4140,4145,4146,4148,4152,4163,4165,4166,4169,4170,4172,4177,4178,4180,4184,4193,4194,4196,4200,4208,4227,4229,4230,4233,4234,4236,4241,4242,4244,4248,4257,4258,4260,4264,4272,4289,4290,4292,4296,4304,4320,4355,4357,4358,4361,4362]
private def rs4 : List Entry := []
theorem c4 : Covered es (part o f a4 qs) := certify es classes accepted rs4 (by decide +kernel) (by decide +kernel)
def a5 : List Nat := [4364,4369,4370,4372,4376,4385,4386,4388,4392,4400,4417,4418,4420,4424,4432,4448,4481,4482,4484,4488,4496,4512,4544,4614,4618,4620,4626,4628,4632,4642,4644,4648,4656,4674,4676,4680,4688,4704,4738,4740,4744,4752,4768,4800,4866,4868,4872,4880,4896,4928,4992,5125,5129,5132,5137,5140,5144,5153,5156,5160,5168,5185,5188,5192]
private def rs5 : List Entry := []
theorem c5 : Covered es (part o f a5 qs) := certify es classes accepted rs5 (by decide +kernel) (by decide +kernel)
def a6 : List Nat := [5200,5216,5249,5252,5256,5264,5280,5312,5377,5380,5384,5392,5408,5440,5504,5636,5640,5648,5664,5696,5760,5888,6147,6658,7169,7680]
private def rs6 : List Entry := []
theorem c6 : Covered es (part o f a6 qs) := certify es classes accepted rs6 (by decide +kernel) (by decide +kernel)
end EFLM29Three.V26_01
