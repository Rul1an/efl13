module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.TriFiveTargets
public import EFL13.M33Three.TriFiveBlock024
public import EFL13.M33Three.TriFiveBlock025
public import EFL13.M33Three.TriFiveBlock026
public import EFL13.M33Three.TriFiveBlock027
public import EFL13.M33Three.TriFiveBlock028
public import EFL13.M33Three.TriFiveBlock029
public import EFL13.M33Three.TriFiveBlock030
public import EFL13.M33Three.TriFiveBlock031
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets3 : Layer := [s8_288,s8_289,s8_290,s8_291,s8_292,s8_293,s8_294,s8_295,s8_296,s8_297,s8_298,s8_299,s8_300,s8_301,s8_302,s8_303,s8_304,s8_305,s8_306,s8_307,s8_308,s8_309,s8_310,s8_311,s8_312,s8_313,s8_314,s8_315,s8_316,s8_317,s8_318,s8_319,s8_320,s8_321,s8_322,s8_323,s8_324,s8_325,s8_326,s8_327,s8_328,s8_329,s8_330,s8_331,s8_332,s8_333,s8_334,s8_335,s8_336,s8_337,s8_338,s8_339,s8_340,s8_341,s8_342,s8_343,s8_344,s8_345,s8_346,s8_347,s8_348,s8_349,s8_350,s8_351,s8_352,s8_353,s8_354,s8_355,s8_356,s8_357,s8_358,s8_359,s8_360,s8_361,s8_362,s8_363,s8_364,s8_365,s8_366,s8_367,s8_368,s8_369,s8_370,s8_371,s8_372,s8_373,s8_374,s8_375,s8_376,s8_377,s8_378,s8_379,s8_380,s8_381,s8_382,s8_383]
theorem covers3 : ∀ s ∈ targets3, Catalogue8 s := by
  intro s h
  simp only [targets3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨13,R288.data,by decide +kernel,by decide +kernel,by decide +kernel,R288.all⟩
  · exact ⟨13,R289.data,by decide +kernel,by decide +kernel,by decide +kernel,R289.all⟩
  · exact ⟨11,R290.data,by decide +kernel,by decide +kernel,by decide +kernel,R290.all⟩
  · exact ⟨7,R291.data,by decide +kernel,by decide +kernel,by decide +kernel,R291.all⟩
  · exact ⟨11,R292.data,by decide +kernel,by decide +kernel,by decide +kernel,R292.all⟩
  · exact ⟨11,R293.data,by decide +kernel,by decide +kernel,by decide +kernel,R293.all⟩
  · exact ⟨9,R294.data,by decide +kernel,by decide +kernel,by decide +kernel,R294.all⟩
  · exact ⟨9,R295.data,by decide +kernel,by decide +kernel,by decide +kernel,R295.all⟩
  · exact ⟨14,R296.data,by decide +kernel,by decide +kernel,by decide +kernel,R296.all⟩
  · exact ⟨10,R297.data,by decide +kernel,by decide +kernel,by decide +kernel,R297.all⟩
  · exact ⟨11,R298.data,by decide +kernel,by decide +kernel,by decide +kernel,R298.all⟩
  · exact ⟨9,R299.data,by decide +kernel,by decide +kernel,by decide +kernel,R299.all⟩
  · exact ⟨11,R300.data,by decide +kernel,by decide +kernel,by decide +kernel,R300.all⟩
  · exact ⟨11,R301.data,by decide +kernel,by decide +kernel,by decide +kernel,R301.all⟩
  · exact ⟨11,R302.data,by decide +kernel,by decide +kernel,by decide +kernel,R302.all⟩
  · exact ⟨8,R303.data,by decide +kernel,by decide +kernel,by decide +kernel,R303.all⟩
  · exact ⟨13,R304.data,by decide +kernel,by decide +kernel,by decide +kernel,R304.all⟩
  · exact ⟨10,R305.data,by decide +kernel,by decide +kernel,by decide +kernel,R305.all⟩
  · exact ⟨12,R306.data,by decide +kernel,by decide +kernel,by decide +kernel,R306.all⟩
  · exact ⟨9,R307.data,by decide +kernel,by decide +kernel,by decide +kernel,R307.all⟩
  · exact ⟨11,R308.data,by decide +kernel,by decide +kernel,by decide +kernel,R308.all⟩
  · exact ⟨15,R309.data,by decide +kernel,by decide +kernel,by decide +kernel,R309.all⟩
  · exact ⟨11,R310.data,by decide +kernel,by decide +kernel,by decide +kernel,R310.all⟩
  · exact ⟨10,R311.data,by decide +kernel,by decide +kernel,by decide +kernel,R311.all⟩
  · exact ⟨9,R312.data,by decide +kernel,by decide +kernel,by decide +kernel,R312.all⟩
  · exact ⟨10,R313.data,by decide +kernel,by decide +kernel,by decide +kernel,R313.all⟩
  · exact ⟨12,R314.data,by decide +kernel,by decide +kernel,by decide +kernel,R314.all⟩
  · exact ⟨9,R315.data,by decide +kernel,by decide +kernel,by decide +kernel,R315.all⟩
  · exact ⟨9,R316.data,by decide +kernel,by decide +kernel,by decide +kernel,R316.all⟩
  · exact ⟨10,R317.data,by decide +kernel,by decide +kernel,by decide +kernel,R317.all⟩
  · exact ⟨11,R318.data,by decide +kernel,by decide +kernel,by decide +kernel,R318.all⟩
  · exact ⟨9,R319.data,by decide +kernel,by decide +kernel,by decide +kernel,R319.all⟩
  · exact ⟨11,R320.data,by decide +kernel,by decide +kernel,by decide +kernel,R320.all⟩
  · exact ⟨13,R321.data,by decide +kernel,by decide +kernel,by decide +kernel,R321.all⟩
  · exact ⟨19,R322.data,by decide +kernel,by decide +kernel,by decide +kernel,R322.all⟩
  · exact ⟨10,R323.data,by decide +kernel,by decide +kernel,by decide +kernel,R323.all⟩
  · exact ⟨9,R324.data,by decide +kernel,by decide +kernel,by decide +kernel,R324.all⟩
  · exact ⟨10,R325.data,by decide +kernel,by decide +kernel,by decide +kernel,R325.all⟩
  · exact ⟨11,R326.data,by decide +kernel,by decide +kernel,by decide +kernel,R326.all⟩
  · exact ⟨10,R327.data,by decide +kernel,by decide +kernel,by decide +kernel,R327.all⟩
  · exact ⟨9,R328.data,by decide +kernel,by decide +kernel,by decide +kernel,R328.all⟩
  · exact ⟨10,R329.data,by decide +kernel,by decide +kernel,by decide +kernel,R329.all⟩
  · exact ⟨11,R330.data,by decide +kernel,by decide +kernel,by decide +kernel,R330.all⟩
  · exact ⟨11,R331.data,by decide +kernel,by decide +kernel,by decide +kernel,R331.all⟩
  · exact ⟨10,R332.data,by decide +kernel,by decide +kernel,by decide +kernel,R332.all⟩
  · exact ⟨9,R333.data,by decide +kernel,by decide +kernel,by decide +kernel,R333.all⟩
  · exact ⟨10,R334.data,by decide +kernel,by decide +kernel,by decide +kernel,R334.all⟩
  · exact ⟨9,R335.data,by decide +kernel,by decide +kernel,by decide +kernel,R335.all⟩
  · exact ⟨9,R336.data,by decide +kernel,by decide +kernel,by decide +kernel,R336.all⟩
  · exact ⟨11,R337.data,by decide +kernel,by decide +kernel,by decide +kernel,R337.all⟩
  · exact ⟨13,R338.data,by decide +kernel,by decide +kernel,by decide +kernel,R338.all⟩
  · exact ⟨11,R339.data,by decide +kernel,by decide +kernel,by decide +kernel,R339.all⟩
  · exact ⟨11,R340.data,by decide +kernel,by decide +kernel,by decide +kernel,R340.all⟩
  · exact ⟨9,R341.data,by decide +kernel,by decide +kernel,by decide +kernel,R341.all⟩
  · exact ⟨9,R342.data,by decide +kernel,by decide +kernel,by decide +kernel,R342.all⟩
  · exact ⟨10,R343.data,by decide +kernel,by decide +kernel,by decide +kernel,R343.all⟩
  · exact ⟨10,R344.data,by decide +kernel,by decide +kernel,by decide +kernel,R344.all⟩
  · exact ⟨13,R345.data,by decide +kernel,by decide +kernel,by decide +kernel,R345.all⟩
  · exact ⟨13,R346.data,by decide +kernel,by decide +kernel,by decide +kernel,R346.all⟩
  · exact ⟨9,R347.data,by decide +kernel,by decide +kernel,by decide +kernel,R347.all⟩
  · exact ⟨9,R348.data,by decide +kernel,by decide +kernel,by decide +kernel,R348.all⟩
  · exact ⟨10,R349.data,by decide +kernel,by decide +kernel,by decide +kernel,R349.all⟩
  · exact ⟨13,R350.data,by decide +kernel,by decide +kernel,by decide +kernel,R350.all⟩
  · exact ⟨12,R351.data,by decide +kernel,by decide +kernel,by decide +kernel,R351.all⟩
  · exact ⟨10,R352.data,by decide +kernel,by decide +kernel,by decide +kernel,R352.all⟩
  · exact ⟨12,R353.data,by decide +kernel,by decide +kernel,by decide +kernel,R353.all⟩
  · exact ⟨11,R354.data,by decide +kernel,by decide +kernel,by decide +kernel,R354.all⟩
  · exact ⟨12,R355.data,by decide +kernel,by decide +kernel,by decide +kernel,R355.all⟩
  · exact ⟨9,R356.data,by decide +kernel,by decide +kernel,by decide +kernel,R356.all⟩
  · exact ⟨12,R357.data,by decide +kernel,by decide +kernel,by decide +kernel,R357.all⟩
  · exact ⟨14,R358.data,by decide +kernel,by decide +kernel,by decide +kernel,R358.all⟩
  · exact ⟨11,R359.data,by decide +kernel,by decide +kernel,by decide +kernel,R359.all⟩
  · exact ⟨9,R360.data,by decide +kernel,by decide +kernel,by decide +kernel,R360.all⟩
  · exact ⟨12,R361.data,by decide +kernel,by decide +kernel,by decide +kernel,R361.all⟩
  · exact ⟨9,R362.data,by decide +kernel,by decide +kernel,by decide +kernel,R362.all⟩
  · exact ⟨9,R363.data,by decide +kernel,by decide +kernel,by decide +kernel,R363.all⟩
  · exact ⟨9,R364.data,by decide +kernel,by decide +kernel,by decide +kernel,R364.all⟩
  · exact ⟨10,R365.data,by decide +kernel,by decide +kernel,by decide +kernel,R365.all⟩
  · exact ⟨13,R366.data,by decide +kernel,by decide +kernel,by decide +kernel,R366.all⟩
  · exact ⟨11,R367.data,by decide +kernel,by decide +kernel,by decide +kernel,R367.all⟩
  · exact ⟨10,R368.data,by decide +kernel,by decide +kernel,by decide +kernel,R368.all⟩
  · exact ⟨11,R369.data,by decide +kernel,by decide +kernel,by decide +kernel,R369.all⟩
  · exact ⟨13,R370.data,by decide +kernel,by decide +kernel,by decide +kernel,R370.all⟩
  · exact ⟨7,R371.data,by decide +kernel,by decide +kernel,by decide +kernel,R371.all⟩
  · exact ⟨10,R372.data,by decide +kernel,by decide +kernel,by decide +kernel,R372.all⟩
  · exact ⟨12,R373.data,by decide +kernel,by decide +kernel,by decide +kernel,R373.all⟩
  · exact ⟨13,R374.data,by decide +kernel,by decide +kernel,by decide +kernel,R374.all⟩
  · exact ⟨12,R375.data,by decide +kernel,by decide +kernel,by decide +kernel,R375.all⟩
  · exact ⟨11,R376.data,by decide +kernel,by decide +kernel,by decide +kernel,R376.all⟩
  · exact ⟨13,R377.data,by decide +kernel,by decide +kernel,by decide +kernel,R377.all⟩
  · exact ⟨10,R378.data,by decide +kernel,by decide +kernel,by decide +kernel,R378.all⟩
  · exact ⟨13,R379.data,by decide +kernel,by decide +kernel,by decide +kernel,R379.all⟩
  · exact ⟨15,R380.data,by decide +kernel,by decide +kernel,by decide +kernel,R380.all⟩
  · exact ⟨11,R381.data,by decide +kernel,by decide +kernel,by decide +kernel,R381.all⟩
  · exact ⟨11,R382.data,by decide +kernel,by decide +kernel,by decide +kernel,R382.all⟩
  · exact ⟨11,R383.data,by decide +kernel,by decide +kernel,by decide +kernel,R383.all⟩

end EFL13M33Three.TriFive
