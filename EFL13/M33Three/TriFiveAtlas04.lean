module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.TriFiveTargets
public import EFL13.M33Three.TriFiveBlock032
public import EFL13.M33Three.TriFiveBlock033
public import EFL13.M33Three.TriFiveBlock034
public import EFL13.M33Three.TriFiveBlock035
public import EFL13.M33Three.TriFiveBlock036
public import EFL13.M33Three.TriFiveBlock037
public import EFL13.M33Three.TriFiveBlock038
public import EFL13.M33Three.TriFiveBlock039
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets4 : Layer := [s8_384,s8_385,s8_386,s8_387,s8_388,s8_389,s8_390,s8_391,s8_392,s8_393,s8_394,s8_395,s8_396,s8_397,s8_398,s8_399,s8_400,s8_401,s8_402,s8_403,s8_404,s8_405,s8_406,s8_407,s8_408,s8_409,s8_410,s8_411,s8_412,s8_413,s8_414,s8_415,s8_416,s8_417,s8_418,s8_419,s8_420,s8_421,s8_422,s8_423,s8_424,s8_425,s8_426,s8_427,s8_428,s8_429,s8_430,s8_431,s8_432,s8_433,s8_434,s8_435,s8_436,s8_437,s8_438,s8_439,s8_440,s8_441,s8_442,s8_443,s8_444,s8_445,s8_446,s8_447,s8_448,s8_449,s8_450,s8_451,s8_452,s8_453,s8_454,s8_455,s8_456,s8_457,s8_458,s8_459,s8_460,s8_461,s8_462,s8_463,s8_464,s8_465,s8_466,s8_467,s8_468,s8_469,s8_470,s8_471,s8_472,s8_473,s8_474,s8_475,s8_476,s8_477,s8_478,s8_479]
theorem covers4 : ∀ s ∈ targets4, Catalogue8 s := by
  intro s h
  simp only [targets4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨10,R384.data,by decide +kernel,by decide +kernel,by decide +kernel,R384.all⟩
  · exact ⟨10,R385.data,by decide +kernel,by decide +kernel,by decide +kernel,R385.all⟩
  · exact ⟨10,R386.data,by decide +kernel,by decide +kernel,by decide +kernel,R386.all⟩
  · exact ⟨9,R387.data,by decide +kernel,by decide +kernel,by decide +kernel,R387.all⟩
  · exact ⟨12,R388.data,by decide +kernel,by decide +kernel,by decide +kernel,R388.all⟩
  · exact ⟨10,R389.data,by decide +kernel,by decide +kernel,by decide +kernel,R389.all⟩
  · exact ⟨13,R390.data,by decide +kernel,by decide +kernel,by decide +kernel,R390.all⟩
  · exact ⟨9,R391.data,by decide +kernel,by decide +kernel,by decide +kernel,R391.all⟩
  · exact ⟨10,R392.data,by decide +kernel,by decide +kernel,by decide +kernel,R392.all⟩
  · exact ⟨9,R393.data,by decide +kernel,by decide +kernel,by decide +kernel,R393.all⟩
  · exact ⟨10,R394.data,by decide +kernel,by decide +kernel,by decide +kernel,R394.all⟩
  · exact ⟨13,R395.data,by decide +kernel,by decide +kernel,by decide +kernel,R395.all⟩
  · exact ⟨11,R396.data,by decide +kernel,by decide +kernel,by decide +kernel,R396.all⟩
  · exact ⟨15,R397.data,by decide +kernel,by decide +kernel,by decide +kernel,R397.all⟩
  · exact ⟨10,R398.data,by decide +kernel,by decide +kernel,by decide +kernel,R398.all⟩
  · exact ⟨10,R399.data,by decide +kernel,by decide +kernel,by decide +kernel,R399.all⟩
  · exact ⟨12,R400.data,by decide +kernel,by decide +kernel,by decide +kernel,R400.all⟩
  · exact ⟨9,R401.data,by decide +kernel,by decide +kernel,by decide +kernel,R401.all⟩
  · exact ⟨12,R402.data,by decide +kernel,by decide +kernel,by decide +kernel,R402.all⟩
  · exact ⟨10,R403.data,by decide +kernel,by decide +kernel,by decide +kernel,R403.all⟩
  · exact ⟨9,R404.data,by decide +kernel,by decide +kernel,by decide +kernel,R404.all⟩
  · exact ⟨9,R405.data,by decide +kernel,by decide +kernel,by decide +kernel,R405.all⟩
  · exact ⟨12,R406.data,by decide +kernel,by decide +kernel,by decide +kernel,R406.all⟩
  · exact ⟨10,R407.data,by decide +kernel,by decide +kernel,by decide +kernel,R407.all⟩
  · exact ⟨14,R408.data,by decide +kernel,by decide +kernel,by decide +kernel,R408.all⟩
  · exact ⟨10,R409.data,by decide +kernel,by decide +kernel,by decide +kernel,R409.all⟩
  · exact ⟨10,R410.data,by decide +kernel,by decide +kernel,by decide +kernel,R410.all⟩
  · exact ⟨13,R411.data,by decide +kernel,by decide +kernel,by decide +kernel,R411.all⟩
  · exact ⟨12,R412.data,by decide +kernel,by decide +kernel,by decide +kernel,R412.all⟩
  · exact ⟨12,R413.data,by decide +kernel,by decide +kernel,by decide +kernel,R413.all⟩
  · exact ⟨12,R414.data,by decide +kernel,by decide +kernel,by decide +kernel,R414.all⟩
  · exact ⟨9,R415.data,by decide +kernel,by decide +kernel,by decide +kernel,R415.all⟩
  · exact ⟨12,R416.data,by decide +kernel,by decide +kernel,by decide +kernel,R416.all⟩
  · exact ⟨12,R417.data,by decide +kernel,by decide +kernel,by decide +kernel,R417.all⟩
  · exact ⟨9,R418.data,by decide +kernel,by decide +kernel,by decide +kernel,R418.all⟩
  · exact ⟨10,R419.data,by decide +kernel,by decide +kernel,by decide +kernel,R419.all⟩
  · exact ⟨10,R420.data,by decide +kernel,by decide +kernel,by decide +kernel,R420.all⟩
  · exact ⟨11,R421.data,by decide +kernel,by decide +kernel,by decide +kernel,R421.all⟩
  · exact ⟨13,R422.data,by decide +kernel,by decide +kernel,by decide +kernel,R422.all⟩
  · exact ⟨14,R423.data,by decide +kernel,by decide +kernel,by decide +kernel,R423.all⟩
  · exact ⟨12,R424.data,by decide +kernel,by decide +kernel,by decide +kernel,R424.all⟩
  · exact ⟨9,R425.data,by decide +kernel,by decide +kernel,by decide +kernel,R425.all⟩
  · exact ⟨14,R426.data,by decide +kernel,by decide +kernel,by decide +kernel,R426.all⟩
  · exact ⟨12,R427.data,by decide +kernel,by decide +kernel,by decide +kernel,R427.all⟩
  · exact ⟨10,R428.data,by decide +kernel,by decide +kernel,by decide +kernel,R428.all⟩
  · exact ⟨15,R429.data,by decide +kernel,by decide +kernel,by decide +kernel,R429.all⟩
  · exact ⟨11,R430.data,by decide +kernel,by decide +kernel,by decide +kernel,R430.all⟩
  · exact ⟨12,R431.data,by decide +kernel,by decide +kernel,by decide +kernel,R431.all⟩
  · exact ⟨12,R432.data,by decide +kernel,by decide +kernel,by decide +kernel,R432.all⟩
  · exact ⟨11,R433.data,by decide +kernel,by decide +kernel,by decide +kernel,R433.all⟩
  · exact ⟨7,R434.data,by decide +kernel,by decide +kernel,by decide +kernel,R434.all⟩
  · exact ⟨12,R435.data,by decide +kernel,by decide +kernel,by decide +kernel,R435.all⟩
  · exact ⟨11,R436.data,by decide +kernel,by decide +kernel,by decide +kernel,R436.all⟩
  · exact ⟨12,R437.data,by decide +kernel,by decide +kernel,by decide +kernel,R437.all⟩
  · exact ⟨11,R438.data,by decide +kernel,by decide +kernel,by decide +kernel,R438.all⟩
  · exact ⟨11,R439.data,by decide +kernel,by decide +kernel,by decide +kernel,R439.all⟩
  · exact ⟨14,R440.data,by decide +kernel,by decide +kernel,by decide +kernel,R440.all⟩
  · exact ⟨12,R441.data,by decide +kernel,by decide +kernel,by decide +kernel,R441.all⟩
  · exact ⟨11,R442.data,by decide +kernel,by decide +kernel,by decide +kernel,R442.all⟩
  · exact ⟨14,R443.data,by decide +kernel,by decide +kernel,by decide +kernel,R443.all⟩
  · exact ⟨12,R444.data,by decide +kernel,by decide +kernel,by decide +kernel,R444.all⟩
  · exact ⟨11,R445.data,by decide +kernel,by decide +kernel,by decide +kernel,R445.all⟩
  · exact ⟨14,R446.data,by decide +kernel,by decide +kernel,by decide +kernel,R446.all⟩
  · exact ⟨11,R447.data,by decide +kernel,by decide +kernel,by decide +kernel,R447.all⟩
  · exact ⟨11,R448.data,by decide +kernel,by decide +kernel,by decide +kernel,R448.all⟩
  · exact ⟨12,R449.data,by decide +kernel,by decide +kernel,by decide +kernel,R449.all⟩
  · exact ⟨11,R450.data,by decide +kernel,by decide +kernel,by decide +kernel,R450.all⟩
  · exact ⟨9,R451.data,by decide +kernel,by decide +kernel,by decide +kernel,R451.all⟩
  · exact ⟨11,R452.data,by decide +kernel,by decide +kernel,by decide +kernel,R452.all⟩
  · exact ⟨10,R453.data,by decide +kernel,by decide +kernel,by decide +kernel,R453.all⟩
  · exact ⟨11,R454.data,by decide +kernel,by decide +kernel,by decide +kernel,R454.all⟩
  · exact ⟨11,R455.data,by decide +kernel,by decide +kernel,by decide +kernel,R455.all⟩
  · exact ⟨7,R456.data,by decide +kernel,by decide +kernel,by decide +kernel,R456.all⟩
  · exact ⟨9,R457.data,by decide +kernel,by decide +kernel,by decide +kernel,R457.all⟩
  · exact ⟨11,R458.data,by decide +kernel,by decide +kernel,by decide +kernel,R458.all⟩
  · exact ⟨10,R459.data,by decide +kernel,by decide +kernel,by decide +kernel,R459.all⟩
  · exact ⟨10,R460.data,by decide +kernel,by decide +kernel,by decide +kernel,R460.all⟩
  · exact ⟨11,R461.data,by decide +kernel,by decide +kernel,by decide +kernel,R461.all⟩
  · exact ⟨13,R462.data,by decide +kernel,by decide +kernel,by decide +kernel,R462.all⟩
  · exact ⟨11,R463.data,by decide +kernel,by decide +kernel,by decide +kernel,R463.all⟩
  · exact ⟨9,R464.data,by decide +kernel,by decide +kernel,by decide +kernel,R464.all⟩
  · exact ⟨9,R465.data,by decide +kernel,by decide +kernel,by decide +kernel,R465.all⟩
  · exact ⟨13,R466.data,by decide +kernel,by decide +kernel,by decide +kernel,R466.all⟩
  · exact ⟨12,R467.data,by decide +kernel,by decide +kernel,by decide +kernel,R467.all⟩
  · exact ⟨12,R468.data,by decide +kernel,by decide +kernel,by decide +kernel,R468.all⟩
  · exact ⟨10,R469.data,by decide +kernel,by decide +kernel,by decide +kernel,R469.all⟩
  · exact ⟨12,R470.data,by decide +kernel,by decide +kernel,by decide +kernel,R470.all⟩
  · exact ⟨10,R471.data,by decide +kernel,by decide +kernel,by decide +kernel,R471.all⟩
  · exact ⟨11,R472.data,by decide +kernel,by decide +kernel,by decide +kernel,R472.all⟩
  · exact ⟨7,R473.data,by decide +kernel,by decide +kernel,by decide +kernel,R473.all⟩
  · exact ⟨11,R474.data,by decide +kernel,by decide +kernel,by decide +kernel,R474.all⟩
  · exact ⟨9,R475.data,by decide +kernel,by decide +kernel,by decide +kernel,R475.all⟩
  · exact ⟨14,R476.data,by decide +kernel,by decide +kernel,by decide +kernel,R476.all⟩
  · exact ⟨9,R477.data,by decide +kernel,by decide +kernel,by decide +kernel,R477.all⟩
  · exact ⟨11,R478.data,by decide +kernel,by decide +kernel,by decide +kernel,R478.all⟩
  · exact ⟨11,R479.data,by decide +kernel,by decide +kernel,by decide +kernel,R479.all⟩

end EFL13M33Three.TriFive
