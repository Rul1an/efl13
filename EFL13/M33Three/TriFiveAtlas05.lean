module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.TriFiveTargets
public import EFL13.M33Three.TriFiveBlock040
public import EFL13.M33Three.TriFiveBlock041
public import EFL13.M33Three.TriFiveBlock042
public import EFL13.M33Three.TriFiveBlock043
public import EFL13.M33Three.TriFiveBlock044
public import EFL13.M33Three.TriFiveBlock045
public import EFL13.M33Three.TriFiveBlock046
public import EFL13.M33Three.TriFiveBlock047
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets5 : Layer := [s8_480,s8_481,s8_482,s8_483,s8_484,s8_485,s8_486,s8_487,s8_488,s8_489,s8_490,s8_491,s8_492,s8_493,s8_494,s8_495,s8_496,s8_497,s8_498,s8_499,s8_500,s8_501,s8_502,s8_503,s8_504,s8_505,s8_506,s8_507,s8_508,s8_509,s8_510,s8_511,s8_512,s8_513,s8_514,s8_515,s8_516,s8_517,s8_518,s8_519,s8_520,s8_521,s8_522,s8_523,s8_524,s8_525,s8_526,s8_527,s8_528,s8_529,s8_530,s8_531,s8_532,s8_533,s8_534,s8_535,s8_536,s8_537,s8_538,s8_539,s8_540,s8_541,s8_542,s8_543,s8_544,s8_545,s8_546,s8_547,s8_548,s8_549,s8_550,s8_551,s8_552,s8_553,s8_554,s8_555,s8_556,s8_557,s8_558,s8_559,s8_560,s8_561,s8_562,s8_563,s8_564,s8_565,s8_566,s8_567,s8_568,s8_569,s8_570,s8_571,s8_572,s8_573,s8_574,s8_575]
theorem covers5 : ∀ s ∈ targets5, Catalogue8 s := by
  intro s h
  simp only [targets5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨9,R480.data,by decide +kernel,by decide +kernel,by decide +kernel,R480.all⟩
  · exact ⟨13,R481.data,by decide +kernel,by decide +kernel,by decide +kernel,R481.all⟩
  · exact ⟨11,R482.data,by decide +kernel,by decide +kernel,by decide +kernel,R482.all⟩
  · exact ⟨10,R483.data,by decide +kernel,by decide +kernel,by decide +kernel,R483.all⟩
  · exact ⟨9,R484.data,by decide +kernel,by decide +kernel,by decide +kernel,R484.all⟩
  · exact ⟨9,R485.data,by decide +kernel,by decide +kernel,by decide +kernel,R485.all⟩
  · exact ⟨11,R486.data,by decide +kernel,by decide +kernel,by decide +kernel,R486.all⟩
  · exact ⟨12,R487.data,by decide +kernel,by decide +kernel,by decide +kernel,R487.all⟩
  · exact ⟨9,R488.data,by decide +kernel,by decide +kernel,by decide +kernel,R488.all⟩
  · exact ⟨12,R489.data,by decide +kernel,by decide +kernel,by decide +kernel,R489.all⟩
  · exact ⟨9,R490.data,by decide +kernel,by decide +kernel,by decide +kernel,R490.all⟩
  · exact ⟨9,R491.data,by decide +kernel,by decide +kernel,by decide +kernel,R491.all⟩
  · exact ⟨15,R492.data,by decide +kernel,by decide +kernel,by decide +kernel,R492.all⟩
  · exact ⟨10,R493.data,by decide +kernel,by decide +kernel,by decide +kernel,R493.all⟩
  · exact ⟨10,R494.data,by decide +kernel,by decide +kernel,by decide +kernel,R494.all⟩
  · exact ⟨11,R495.data,by decide +kernel,by decide +kernel,by decide +kernel,R495.all⟩
  · exact ⟨12,R496.data,by decide +kernel,by decide +kernel,by decide +kernel,R496.all⟩
  · exact ⟨11,R497.data,by decide +kernel,by decide +kernel,by decide +kernel,R497.all⟩
  · exact ⟨11,R498.data,by decide +kernel,by decide +kernel,by decide +kernel,R498.all⟩
  · exact ⟨11,R499.data,by decide +kernel,by decide +kernel,by decide +kernel,R499.all⟩
  · exact ⟨18,R500.data,by decide +kernel,by decide +kernel,by decide +kernel,R500.all⟩
  · exact ⟨9,R501.data,by decide +kernel,by decide +kernel,by decide +kernel,R501.all⟩
  · exact ⟨11,R502.data,by decide +kernel,by decide +kernel,by decide +kernel,R502.all⟩
  · exact ⟨12,R503.data,by decide +kernel,by decide +kernel,by decide +kernel,R503.all⟩
  · exact ⟨9,R504.data,by decide +kernel,by decide +kernel,by decide +kernel,R504.all⟩
  · exact ⟨11,R505.data,by decide +kernel,by decide +kernel,by decide +kernel,R505.all⟩
  · exact ⟨12,R506.data,by decide +kernel,by decide +kernel,by decide +kernel,R506.all⟩
  · exact ⟨14,R507.data,by decide +kernel,by decide +kernel,by decide +kernel,R507.all⟩
  · exact ⟨11,R508.data,by decide +kernel,by decide +kernel,by decide +kernel,R508.all⟩
  · exact ⟨11,R509.data,by decide +kernel,by decide +kernel,by decide +kernel,R509.all⟩
  · exact ⟨12,R510.data,by decide +kernel,by decide +kernel,by decide +kernel,R510.all⟩
  · exact ⟨13,R511.data,by decide +kernel,by decide +kernel,by decide +kernel,R511.all⟩
  · exact ⟨14,R512.data,by decide +kernel,by decide +kernel,by decide +kernel,R512.all⟩
  · exact ⟨14,R513.data,by decide +kernel,by decide +kernel,by decide +kernel,R513.all⟩
  · exact ⟨12,R514.data,by decide +kernel,by decide +kernel,by decide +kernel,R514.all⟩
  · exact ⟨16,R515.data,by decide +kernel,by decide +kernel,by decide +kernel,R515.all⟩
  · exact ⟨10,R516.data,by decide +kernel,by decide +kernel,by decide +kernel,R516.all⟩
  · exact ⟨10,R517.data,by decide +kernel,by decide +kernel,by decide +kernel,R517.all⟩
  · exact ⟨12,R518.data,by decide +kernel,by decide +kernel,by decide +kernel,R518.all⟩
  · exact ⟨10,R519.data,by decide +kernel,by decide +kernel,by decide +kernel,R519.all⟩
  · exact ⟨12,R520.data,by decide +kernel,by decide +kernel,by decide +kernel,R520.all⟩
  · exact ⟨12,R521.data,by decide +kernel,by decide +kernel,by decide +kernel,R521.all⟩
  · exact ⟨11,R522.data,by decide +kernel,by decide +kernel,by decide +kernel,R522.all⟩
  · exact ⟨13,R523.data,by decide +kernel,by decide +kernel,by decide +kernel,R523.all⟩
  · exact ⟨9,R524.data,by decide +kernel,by decide +kernel,by decide +kernel,R524.all⟩
  · exact ⟨9,R525.data,by decide +kernel,by decide +kernel,by decide +kernel,R525.all⟩
  · exact ⟨12,R526.data,by decide +kernel,by decide +kernel,by decide +kernel,R526.all⟩
  · exact ⟨11,R527.data,by decide +kernel,by decide +kernel,by decide +kernel,R527.all⟩
  · exact ⟨9,R528.data,by decide +kernel,by decide +kernel,by decide +kernel,R528.all⟩
  · exact ⟨10,R529.data,by decide +kernel,by decide +kernel,by decide +kernel,R529.all⟩
  · exact ⟨10,R530.data,by decide +kernel,by decide +kernel,by decide +kernel,R530.all⟩
  · exact ⟨9,R531.data,by decide +kernel,by decide +kernel,by decide +kernel,R531.all⟩
  · exact ⟨10,R532.data,by decide +kernel,by decide +kernel,by decide +kernel,R532.all⟩
  · exact ⟨11,R533.data,by decide +kernel,by decide +kernel,by decide +kernel,R533.all⟩
  · exact ⟨9,R534.data,by decide +kernel,by decide +kernel,by decide +kernel,R534.all⟩
  · exact ⟨11,R535.data,by decide +kernel,by decide +kernel,by decide +kernel,R535.all⟩
  · exact ⟨12,R536.data,by decide +kernel,by decide +kernel,by decide +kernel,R536.all⟩
  · exact ⟨12,R537.data,by decide +kernel,by decide +kernel,by decide +kernel,R537.all⟩
  · exact ⟨14,R538.data,by decide +kernel,by decide +kernel,by decide +kernel,R538.all⟩
  · exact ⟨10,R539.data,by decide +kernel,by decide +kernel,by decide +kernel,R539.all⟩
  · exact ⟨11,R540.data,by decide +kernel,by decide +kernel,by decide +kernel,R540.all⟩
  · exact ⟨12,R541.data,by decide +kernel,by decide +kernel,by decide +kernel,R541.all⟩
  · exact ⟨10,R542.data,by decide +kernel,by decide +kernel,by decide +kernel,R542.all⟩
  · exact ⟨12,R543.data,by decide +kernel,by decide +kernel,by decide +kernel,R543.all⟩
  · exact ⟨9,R544.data,by decide +kernel,by decide +kernel,by decide +kernel,R544.all⟩
  · exact ⟨15,R545.data,by decide +kernel,by decide +kernel,by decide +kernel,R545.all⟩
  · exact ⟨12,R546.data,by decide +kernel,by decide +kernel,by decide +kernel,R546.all⟩
  · exact ⟨11,R547.data,by decide +kernel,by decide +kernel,by decide +kernel,R547.all⟩
  · exact ⟨11,R548.data,by decide +kernel,by decide +kernel,by decide +kernel,R548.all⟩
  · exact ⟨10,R549.data,by decide +kernel,by decide +kernel,by decide +kernel,R549.all⟩
  · exact ⟨9,R550.data,by decide +kernel,by decide +kernel,by decide +kernel,R550.all⟩
  · exact ⟨12,R551.data,by decide +kernel,by decide +kernel,by decide +kernel,R551.all⟩
  · exact ⟨10,R552.data,by decide +kernel,by decide +kernel,by decide +kernel,R552.all⟩
  · exact ⟨12,R553.data,by decide +kernel,by decide +kernel,by decide +kernel,R553.all⟩
  · exact ⟨10,R554.data,by decide +kernel,by decide +kernel,by decide +kernel,R554.all⟩
  · exact ⟨15,R555.data,by decide +kernel,by decide +kernel,by decide +kernel,R555.all⟩
  · exact ⟨11,R556.data,by decide +kernel,by decide +kernel,by decide +kernel,R556.all⟩
  · exact ⟨13,R557.data,by decide +kernel,by decide +kernel,by decide +kernel,R557.all⟩
  · exact ⟨13,R558.data,by decide +kernel,by decide +kernel,by decide +kernel,R558.all⟩
  · exact ⟨9,R559.data,by decide +kernel,by decide +kernel,by decide +kernel,R559.all⟩
  · exact ⟨10,R560.data,by decide +kernel,by decide +kernel,by decide +kernel,R560.all⟩
  · exact ⟨12,R561.data,by decide +kernel,by decide +kernel,by decide +kernel,R561.all⟩
  · exact ⟨11,R562.data,by decide +kernel,by decide +kernel,by decide +kernel,R562.all⟩
  · exact ⟨11,R563.data,by decide +kernel,by decide +kernel,by decide +kernel,R563.all⟩
  · exact ⟨14,R564.data,by decide +kernel,by decide +kernel,by decide +kernel,R564.all⟩
  · exact ⟨11,R565.data,by decide +kernel,by decide +kernel,by decide +kernel,R565.all⟩
  · exact ⟨13,R566.data,by decide +kernel,by decide +kernel,by decide +kernel,R566.all⟩
  · exact ⟨9,R567.data,by decide +kernel,by decide +kernel,by decide +kernel,R567.all⟩
  · exact ⟨9,R568.data,by decide +kernel,by decide +kernel,by decide +kernel,R568.all⟩
  · exact ⟨11,R569.data,by decide +kernel,by decide +kernel,by decide +kernel,R569.all⟩
  · exact ⟨11,R570.data,by decide +kernel,by decide +kernel,by decide +kernel,R570.all⟩
  · exact ⟨11,R571.data,by decide +kernel,by decide +kernel,by decide +kernel,R571.all⟩
  · exact ⟨13,R572.data,by decide +kernel,by decide +kernel,by decide +kernel,R572.all⟩
  · exact ⟨11,R573.data,by decide +kernel,by decide +kernel,by decide +kernel,R573.all⟩
  · exact ⟨10,R574.data,by decide +kernel,by decide +kernel,by decide +kernel,R574.all⟩
  · exact ⟨10,R575.data,by decide +kernel,by decide +kernel,by decide +kernel,R575.all⟩

end EFL13M33Three.TriFive
