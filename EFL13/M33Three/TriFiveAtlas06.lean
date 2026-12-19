module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.TriFiveTargets
public import EFL13.M33Three.TriFiveBlock048
public import EFL13.M33Three.TriFiveBlock049
public import EFL13.M33Three.TriFiveBlock050
public import EFL13.M33Three.TriFiveBlock051
public import EFL13.M33Three.TriFiveBlock052
public import EFL13.M33Three.TriFiveBlock053
public import EFL13.M33Three.TriFiveBlock054
public import EFL13.M33Three.TriFiveBlock055
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets6 : Layer := [s8_576,s8_577,s8_578,s8_579,s8_580,s8_581,s8_582,s8_583,s8_584,s8_585,s8_586,s8_587,s8_588,s8_589,s8_590,s8_591,s8_592,s8_593,s8_594,s8_595,s8_596,s8_597,s8_598,s8_599,s8_600,s8_601,s8_602,s8_603,s8_604,s8_605,s8_606,s8_607,s8_608,s8_609,s8_610,s8_611,s8_612,s8_613,s8_614,s8_615,s8_616,s8_617,s8_618,s8_619,s8_620,s8_621,s8_622,s8_623,s8_624,s8_625,s8_626,s8_627,s8_628,s8_629,s8_630,s8_631,s8_632,s8_633,s8_634,s8_635,s8_636,s8_637,s8_638,s8_639,s8_640,s8_641,s8_642,s8_643,s8_644,s8_645,s8_646,s8_647,s8_648,s8_649,s8_650,s8_651,s8_652,s8_653,s8_654,s8_655,s8_656,s8_657,s8_658,s8_659,s8_660,s8_661,s8_662,s8_663,s8_664,s8_665,s8_666,s8_667,s8_668,s8_669,s8_670,s8_671]
theorem covers6 : ∀ s ∈ targets6, Catalogue8 s := by
  intro s h
  simp only [targets6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,R576.data,by decide +kernel,by decide +kernel,by decide +kernel,R576.all⟩
  · exact ⟨9,R577.data,by decide +kernel,by decide +kernel,by decide +kernel,R577.all⟩
  · exact ⟨13,R578.data,by decide +kernel,by decide +kernel,by decide +kernel,R578.all⟩
  · exact ⟨11,R579.data,by decide +kernel,by decide +kernel,by decide +kernel,R579.all⟩
  · exact ⟨11,R580.data,by decide +kernel,by decide +kernel,by decide +kernel,R580.all⟩
  · exact ⟨11,R581.data,by decide +kernel,by decide +kernel,by decide +kernel,R581.all⟩
  · exact ⟨13,R582.data,by decide +kernel,by decide +kernel,by decide +kernel,R582.all⟩
  · exact ⟨11,R583.data,by decide +kernel,by decide +kernel,by decide +kernel,R583.all⟩
  · exact ⟨11,R584.data,by decide +kernel,by decide +kernel,by decide +kernel,R584.all⟩
  · exact ⟨11,R585.data,by decide +kernel,by decide +kernel,by decide +kernel,R585.all⟩
  · exact ⟨9,R586.data,by decide +kernel,by decide +kernel,by decide +kernel,R586.all⟩
  · exact ⟨10,R587.data,by decide +kernel,by decide +kernel,by decide +kernel,R587.all⟩
  · exact ⟨13,R588.data,by decide +kernel,by decide +kernel,by decide +kernel,R588.all⟩
  · exact ⟨13,R589.data,by decide +kernel,by decide +kernel,by decide +kernel,R589.all⟩
  · exact ⟨11,R590.data,by decide +kernel,by decide +kernel,by decide +kernel,R590.all⟩
  · exact ⟨7,R591.data,by decide +kernel,by decide +kernel,by decide +kernel,R591.all⟩
  · exact ⟨9,R592.data,by decide +kernel,by decide +kernel,by decide +kernel,R592.all⟩
  · exact ⟨9,R593.data,by decide +kernel,by decide +kernel,by decide +kernel,R593.all⟩
  · exact ⟨11,R594.data,by decide +kernel,by decide +kernel,by decide +kernel,R594.all⟩
  · exact ⟨11,R595.data,by decide +kernel,by decide +kernel,by decide +kernel,R595.all⟩
  · exact ⟨12,R596.data,by decide +kernel,by decide +kernel,by decide +kernel,R596.all⟩
  · exact ⟨16,R597.data,by decide +kernel,by decide +kernel,by decide +kernel,R597.all⟩
  · exact ⟨9,R598.data,by decide +kernel,by decide +kernel,by decide +kernel,R598.all⟩
  · exact ⟨15,R599.data,by decide +kernel,by decide +kernel,by decide +kernel,R599.all⟩
  · exact ⟨10,R600.data,by decide +kernel,by decide +kernel,by decide +kernel,R600.all⟩
  · exact ⟨12,R601.data,by decide +kernel,by decide +kernel,by decide +kernel,R601.all⟩
  · exact ⟨9,R602.data,by decide +kernel,by decide +kernel,by decide +kernel,R602.all⟩
  · exact ⟨11,R603.data,by decide +kernel,by decide +kernel,by decide +kernel,R603.all⟩
  · exact ⟨11,R604.data,by decide +kernel,by decide +kernel,by decide +kernel,R604.all⟩
  · exact ⟨11,R605.data,by decide +kernel,by decide +kernel,by decide +kernel,R605.all⟩
  · exact ⟨13,R606.data,by decide +kernel,by decide +kernel,by decide +kernel,R606.all⟩
  · exact ⟨11,R607.data,by decide +kernel,by decide +kernel,by decide +kernel,R607.all⟩
  · exact ⟨14,R608.data,by decide +kernel,by decide +kernel,by decide +kernel,R608.all⟩
  · exact ⟨9,R609.data,by decide +kernel,by decide +kernel,by decide +kernel,R609.all⟩
  · exact ⟨9,R610.data,by decide +kernel,by decide +kernel,by decide +kernel,R610.all⟩
  · exact ⟨16,R611.data,by decide +kernel,by decide +kernel,by decide +kernel,R611.all⟩
  · exact ⟨11,R612.data,by decide +kernel,by decide +kernel,by decide +kernel,R612.all⟩
  · exact ⟨8,R613.data,by decide +kernel,by decide +kernel,by decide +kernel,R613.all⟩
  · exact ⟨9,R614.data,by decide +kernel,by decide +kernel,by decide +kernel,R614.all⟩
  · exact ⟨12,R615.data,by decide +kernel,by decide +kernel,by decide +kernel,R615.all⟩
  · exact ⟨8,R616.data,by decide +kernel,by decide +kernel,by decide +kernel,R616.all⟩
  · exact ⟨9,R617.data,by decide +kernel,by decide +kernel,by decide +kernel,R617.all⟩
  · exact ⟨10,R618.data,by decide +kernel,by decide +kernel,by decide +kernel,R618.all⟩
  · exact ⟨12,R619.data,by decide +kernel,by decide +kernel,by decide +kernel,R619.all⟩
  · exact ⟨10,R620.data,by decide +kernel,by decide +kernel,by decide +kernel,R620.all⟩
  · exact ⟨13,R621.data,by decide +kernel,by decide +kernel,by decide +kernel,R621.all⟩
  · exact ⟨12,R622.data,by decide +kernel,by decide +kernel,by decide +kernel,R622.all⟩
  · exact ⟨10,R623.data,by decide +kernel,by decide +kernel,by decide +kernel,R623.all⟩
  · exact ⟨11,R624.data,by decide +kernel,by decide +kernel,by decide +kernel,R624.all⟩
  · exact ⟨9,R625.data,by decide +kernel,by decide +kernel,by decide +kernel,R625.all⟩
  · exact ⟨11,R626.data,by decide +kernel,by decide +kernel,by decide +kernel,R626.all⟩
  · exact ⟨10,R627.data,by decide +kernel,by decide +kernel,by decide +kernel,R627.all⟩
  · exact ⟨12,R628.data,by decide +kernel,by decide +kernel,by decide +kernel,R628.all⟩
  · exact ⟨10,R629.data,by decide +kernel,by decide +kernel,by decide +kernel,R629.all⟩
  · exact ⟨11,R630.data,by decide +kernel,by decide +kernel,by decide +kernel,R630.all⟩
  · exact ⟨12,R631.data,by decide +kernel,by decide +kernel,by decide +kernel,R631.all⟩
  · exact ⟨9,R632.data,by decide +kernel,by decide +kernel,by decide +kernel,R632.all⟩
  · exact ⟨12,R633.data,by decide +kernel,by decide +kernel,by decide +kernel,R633.all⟩
  · exact ⟨9,R634.data,by decide +kernel,by decide +kernel,by decide +kernel,R634.all⟩
  · exact ⟨10,R635.data,by decide +kernel,by decide +kernel,by decide +kernel,R635.all⟩
  · exact ⟨12,R636.data,by decide +kernel,by decide +kernel,by decide +kernel,R636.all⟩
  · exact ⟨9,R637.data,by decide +kernel,by decide +kernel,by decide +kernel,R637.all⟩
  · exact ⟨10,R638.data,by decide +kernel,by decide +kernel,by decide +kernel,R638.all⟩
  · exact ⟨12,R639.data,by decide +kernel,by decide +kernel,by decide +kernel,R639.all⟩
  · exact ⟨10,R640.data,by decide +kernel,by decide +kernel,by decide +kernel,R640.all⟩
  · exact ⟨7,R641.data,by decide +kernel,by decide +kernel,by decide +kernel,R641.all⟩
  · exact ⟨9,R642.data,by decide +kernel,by decide +kernel,by decide +kernel,R642.all⟩
  · exact ⟨12,R643.data,by decide +kernel,by decide +kernel,by decide +kernel,R643.all⟩
  · exact ⟨11,R644.data,by decide +kernel,by decide +kernel,by decide +kernel,R644.all⟩
  · exact ⟨11,R645.data,by decide +kernel,by decide +kernel,by decide +kernel,R645.all⟩
  · exact ⟨12,R646.data,by decide +kernel,by decide +kernel,by decide +kernel,R646.all⟩
  · exact ⟨13,R647.data,by decide +kernel,by decide +kernel,by decide +kernel,R647.all⟩
  · exact ⟨11,R648.data,by decide +kernel,by decide +kernel,by decide +kernel,R648.all⟩
  · exact ⟨10,R649.data,by decide +kernel,by decide +kernel,by decide +kernel,R649.all⟩
  · exact ⟨7,R650.data,by decide +kernel,by decide +kernel,by decide +kernel,R650.all⟩
  · exact ⟨11,R651.data,by decide +kernel,by decide +kernel,by decide +kernel,R651.all⟩
  · exact ⟨10,R652.data,by decide +kernel,by decide +kernel,by decide +kernel,R652.all⟩
  · exact ⟨9,R653.data,by decide +kernel,by decide +kernel,by decide +kernel,R653.all⟩
  · exact ⟨12,R654.data,by decide +kernel,by decide +kernel,by decide +kernel,R654.all⟩
  · exact ⟨12,R655.data,by decide +kernel,by decide +kernel,by decide +kernel,R655.all⟩
  · exact ⟨10,R656.data,by decide +kernel,by decide +kernel,by decide +kernel,R656.all⟩
  · exact ⟨10,R657.data,by decide +kernel,by decide +kernel,by decide +kernel,R657.all⟩
  · exact ⟨10,R658.data,by decide +kernel,by decide +kernel,by decide +kernel,R658.all⟩
  · exact ⟨9,R659.data,by decide +kernel,by decide +kernel,by decide +kernel,R659.all⟩
  · exact ⟨11,R660.data,by decide +kernel,by decide +kernel,by decide +kernel,R660.all⟩
  · exact ⟨11,R661.data,by decide +kernel,by decide +kernel,by decide +kernel,R661.all⟩
  · exact ⟨11,R662.data,by decide +kernel,by decide +kernel,by decide +kernel,R662.all⟩
  · exact ⟨11,R663.data,by decide +kernel,by decide +kernel,by decide +kernel,R663.all⟩
  · exact ⟨10,R664.data,by decide +kernel,by decide +kernel,by decide +kernel,R664.all⟩
  · exact ⟨12,R665.data,by decide +kernel,by decide +kernel,by decide +kernel,R665.all⟩
  · exact ⟨10,R666.data,by decide +kernel,by decide +kernel,by decide +kernel,R666.all⟩
  · exact ⟨10,R667.data,by decide +kernel,by decide +kernel,by decide +kernel,R667.all⟩
  · exact ⟨10,R668.data,by decide +kernel,by decide +kernel,by decide +kernel,R668.all⟩
  · exact ⟨10,R669.data,by decide +kernel,by decide +kernel,by decide +kernel,R669.all⟩
  · exact ⟨9,R670.data,by decide +kernel,by decide +kernel,by decide +kernel,R670.all⟩
  · exact ⟨9,R671.data,by decide +kernel,by decide +kernel,by decide +kernel,R671.all⟩

end EFL13M33Three.TriFive
