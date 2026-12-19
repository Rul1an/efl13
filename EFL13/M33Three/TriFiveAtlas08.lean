module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.TriFiveTargets
public import EFL13.M33Three.TriFiveBlock064
public import EFL13.M33Three.TriFiveBlock065
public import EFL13.M33Three.TriFiveBlock066
public import EFL13.M33Three.TriFiveBlock067
public import EFL13.M33Three.TriFiveBlock068
public import EFL13.M33Three.TriFiveBlock069
public import EFL13.M33Three.TriFiveBlock070
public import EFL13.M33Three.TriFiveBlock071
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets8 : Layer := [s8_768,s8_769,s8_770,s8_771,s8_772,s8_773,s8_774,s8_775,s8_776,s8_777,s8_778,s8_779,s8_780,s8_781,s8_782,s8_783,s8_784,s8_785,s8_786,s8_787,s8_788,s8_789,s8_790,s8_791,s8_792,s8_793,s8_794,s8_795,s8_796,s8_797,s8_798,s8_799,s8_800,s8_801,s8_802,s8_803,s8_804,s8_805,s8_806,s8_807,s8_808,s8_809,s8_810,s8_811,s8_812,s8_813,s8_814,s8_815,s8_816,s8_817,s8_818,s8_819,s8_820,s8_821,s8_822,s8_823,s8_824,s8_825,s8_826,s8_827,s8_828,s8_829,s8_830,s8_831,s8_832,s8_833,s8_834,s8_835,s8_836,s8_837,s8_838,s8_839,s8_840,s8_841,s8_842,s8_843,s8_844,s8_845,s8_846,s8_847,s8_848,s8_849,s8_850,s8_851,s8_852,s8_853,s8_854,s8_855,s8_856,s8_857,s8_858,s8_859,s8_860,s8_861,s8_862,s8_863]
theorem covers8 : ∀ s ∈ targets8, Catalogue8 s := by
  intro s h
  simp only [targets8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨11,R768.data,by decide +kernel,by decide +kernel,by decide +kernel,R768.all⟩
  · exact ⟨12,R769.data,by decide +kernel,by decide +kernel,by decide +kernel,R769.all⟩
  · exact ⟨11,R770.data,by decide +kernel,by decide +kernel,by decide +kernel,R770.all⟩
  · exact ⟨13,R771.data,by decide +kernel,by decide +kernel,by decide +kernel,R771.all⟩
  · exact ⟨13,R772.data,by decide +kernel,by decide +kernel,by decide +kernel,R772.all⟩
  · exact ⟨11,R773.data,by decide +kernel,by decide +kernel,by decide +kernel,R773.all⟩
  · exact ⟨12,R774.data,by decide +kernel,by decide +kernel,by decide +kernel,R774.all⟩
  · exact ⟨11,R775.data,by decide +kernel,by decide +kernel,by decide +kernel,R775.all⟩
  · exact ⟨9,R776.data,by decide +kernel,by decide +kernel,by decide +kernel,R776.all⟩
  · exact ⟨11,R777.data,by decide +kernel,by decide +kernel,by decide +kernel,R777.all⟩
  · exact ⟨11,R778.data,by decide +kernel,by decide +kernel,by decide +kernel,R778.all⟩
  · exact ⟨10,R779.data,by decide +kernel,by decide +kernel,by decide +kernel,R779.all⟩
  · exact ⟨10,R780.data,by decide +kernel,by decide +kernel,by decide +kernel,R780.all⟩
  · exact ⟨12,R781.data,by decide +kernel,by decide +kernel,by decide +kernel,R781.all⟩
  · exact ⟨11,R782.data,by decide +kernel,by decide +kernel,by decide +kernel,R782.all⟩
  · exact ⟨9,R783.data,by decide +kernel,by decide +kernel,by decide +kernel,R783.all⟩
  · exact ⟨9,R784.data,by decide +kernel,by decide +kernel,by decide +kernel,R784.all⟩
  · exact ⟨12,R785.data,by decide +kernel,by decide +kernel,by decide +kernel,R785.all⟩
  · exact ⟨7,R786.data,by decide +kernel,by decide +kernel,by decide +kernel,R786.all⟩
  · exact ⟨12,R787.data,by decide +kernel,by decide +kernel,by decide +kernel,R787.all⟩
  · exact ⟨9,R788.data,by decide +kernel,by decide +kernel,by decide +kernel,R788.all⟩
  · exact ⟨9,R789.data,by decide +kernel,by decide +kernel,by decide +kernel,R789.all⟩
  · exact ⟨9,R790.data,by decide +kernel,by decide +kernel,by decide +kernel,R790.all⟩
  · exact ⟨12,R791.data,by decide +kernel,by decide +kernel,by decide +kernel,R791.all⟩
  · exact ⟨10,R792.data,by decide +kernel,by decide +kernel,by decide +kernel,R792.all⟩
  · exact ⟨11,R793.data,by decide +kernel,by decide +kernel,by decide +kernel,R793.all⟩
  · exact ⟨11,R794.data,by decide +kernel,by decide +kernel,by decide +kernel,R794.all⟩
  · exact ⟨11,R795.data,by decide +kernel,by decide +kernel,by decide +kernel,R795.all⟩
  · exact ⟨10,R796.data,by decide +kernel,by decide +kernel,by decide +kernel,R796.all⟩
  · exact ⟨9,R797.data,by decide +kernel,by decide +kernel,by decide +kernel,R797.all⟩
  · exact ⟨11,R798.data,by decide +kernel,by decide +kernel,by decide +kernel,R798.all⟩
  · exact ⟨12,R799.data,by decide +kernel,by decide +kernel,by decide +kernel,R799.all⟩
  · exact ⟨9,R800.data,by decide +kernel,by decide +kernel,by decide +kernel,R800.all⟩
  · exact ⟨10,R801.data,by decide +kernel,by decide +kernel,by decide +kernel,R801.all⟩
  · exact ⟨12,R802.data,by decide +kernel,by decide +kernel,by decide +kernel,R802.all⟩
  · exact ⟨10,R803.data,by decide +kernel,by decide +kernel,by decide +kernel,R803.all⟩
  · exact ⟨10,R804.data,by decide +kernel,by decide +kernel,by decide +kernel,R804.all⟩
  · exact ⟨11,R805.data,by decide +kernel,by decide +kernel,by decide +kernel,R805.all⟩
  · exact ⟨11,R806.data,by decide +kernel,by decide +kernel,by decide +kernel,R806.all⟩
  · exact ⟨8,R807.data,by decide +kernel,by decide +kernel,by decide +kernel,R807.all⟩
  · exact ⟨12,R808.data,by decide +kernel,by decide +kernel,by decide +kernel,R808.all⟩
  · exact ⟨11,R809.data,by decide +kernel,by decide +kernel,by decide +kernel,R809.all⟩
  · exact ⟨11,R810.data,by decide +kernel,by decide +kernel,by decide +kernel,R810.all⟩
  · exact ⟨11,R811.data,by decide +kernel,by decide +kernel,by decide +kernel,R811.all⟩
  · exact ⟨11,R812.data,by decide +kernel,by decide +kernel,by decide +kernel,R812.all⟩
  · exact ⟨9,R813.data,by decide +kernel,by decide +kernel,by decide +kernel,R813.all⟩
  · exact ⟨14,R814.data,by decide +kernel,by decide +kernel,by decide +kernel,R814.all⟩
  · exact ⟨11,R815.data,by decide +kernel,by decide +kernel,by decide +kernel,R815.all⟩
  · exact ⟨11,R816.data,by decide +kernel,by decide +kernel,by decide +kernel,R816.all⟩
  · exact ⟨12,R817.data,by decide +kernel,by decide +kernel,by decide +kernel,R817.all⟩
  · exact ⟨11,R818.data,by decide +kernel,by decide +kernel,by decide +kernel,R818.all⟩
  · exact ⟨9,R819.data,by decide +kernel,by decide +kernel,by decide +kernel,R819.all⟩
  · exact ⟨10,R820.data,by decide +kernel,by decide +kernel,by decide +kernel,R820.all⟩
  · exact ⟨11,R821.data,by decide +kernel,by decide +kernel,by decide +kernel,R821.all⟩
  · exact ⟨11,R822.data,by decide +kernel,by decide +kernel,by decide +kernel,R822.all⟩
  · exact ⟨11,R823.data,by decide +kernel,by decide +kernel,by decide +kernel,R823.all⟩
  · exact ⟨9,R824.data,by decide +kernel,by decide +kernel,by decide +kernel,R824.all⟩
  · exact ⟨9,R825.data,by decide +kernel,by decide +kernel,by decide +kernel,R825.all⟩
  · exact ⟨13,R826.data,by decide +kernel,by decide +kernel,by decide +kernel,R826.all⟩
  · exact ⟨15,R827.data,by decide +kernel,by decide +kernel,by decide +kernel,R827.all⟩
  · exact ⟨11,R828.data,by decide +kernel,by decide +kernel,by decide +kernel,R828.all⟩
  · exact ⟨14,R829.data,by decide +kernel,by decide +kernel,by decide +kernel,R829.all⟩
  · exact ⟨15,R830.data,by decide +kernel,by decide +kernel,by decide +kernel,R830.all⟩
  · exact ⟨11,R831.data,by decide +kernel,by decide +kernel,by decide +kernel,R831.all⟩
  · exact ⟨13,R832.data,by decide +kernel,by decide +kernel,by decide +kernel,R832.all⟩
  · exact ⟨9,R833.data,by decide +kernel,by decide +kernel,by decide +kernel,R833.all⟩
  · exact ⟨11,R834.data,by decide +kernel,by decide +kernel,by decide +kernel,R834.all⟩
  · exact ⟨11,R835.data,by decide +kernel,by decide +kernel,by decide +kernel,R835.all⟩
  · exact ⟨9,R836.data,by decide +kernel,by decide +kernel,by decide +kernel,R836.all⟩
  · exact ⟨12,R837.data,by decide +kernel,by decide +kernel,by decide +kernel,R837.all⟩
  · exact ⟨11,R838.data,by decide +kernel,by decide +kernel,by decide +kernel,R838.all⟩
  · exact ⟨9,R839.data,by decide +kernel,by decide +kernel,by decide +kernel,R839.all⟩
  · exact ⟨11,R840.data,by decide +kernel,by decide +kernel,by decide +kernel,R840.all⟩
  · exact ⟨13,R841.data,by decide +kernel,by decide +kernel,by decide +kernel,R841.all⟩
  · exact ⟨14,R842.data,by decide +kernel,by decide +kernel,by decide +kernel,R842.all⟩
  · exact ⟨11,R843.data,by decide +kernel,by decide +kernel,by decide +kernel,R843.all⟩
  · exact ⟨9,R844.data,by decide +kernel,by decide +kernel,by decide +kernel,R844.all⟩
  · exact ⟨11,R845.data,by decide +kernel,by decide +kernel,by decide +kernel,R845.all⟩
  · exact ⟨10,R846.data,by decide +kernel,by decide +kernel,by decide +kernel,R846.all⟩
  · exact ⟨9,R847.data,by decide +kernel,by decide +kernel,by decide +kernel,R847.all⟩
  · exact ⟨12,R848.data,by decide +kernel,by decide +kernel,by decide +kernel,R848.all⟩
  · exact ⟨11,R849.data,by decide +kernel,by decide +kernel,by decide +kernel,R849.all⟩
  · exact ⟨15,R850.data,by decide +kernel,by decide +kernel,by decide +kernel,R850.all⟩
  · exact ⟨13,R851.data,by decide +kernel,by decide +kernel,by decide +kernel,R851.all⟩
  · exact ⟨11,R852.data,by decide +kernel,by decide +kernel,by decide +kernel,R852.all⟩
  · exact ⟨11,R853.data,by decide +kernel,by decide +kernel,by decide +kernel,R853.all⟩
  · exact ⟨15,R854.data,by decide +kernel,by decide +kernel,by decide +kernel,R854.all⟩
  · exact ⟨9,R855.data,by decide +kernel,by decide +kernel,by decide +kernel,R855.all⟩
  · exact ⟨13,R856.data,by decide +kernel,by decide +kernel,by decide +kernel,R856.all⟩
  · exact ⟨11,R857.data,by decide +kernel,by decide +kernel,by decide +kernel,R857.all⟩
  · exact ⟨14,R858.data,by decide +kernel,by decide +kernel,by decide +kernel,R858.all⟩
  · exact ⟨11,R859.data,by decide +kernel,by decide +kernel,by decide +kernel,R859.all⟩
  · exact ⟨11,R860.data,by decide +kernel,by decide +kernel,by decide +kernel,R860.all⟩
  · exact ⟨13,R861.data,by decide +kernel,by decide +kernel,by decide +kernel,R861.all⟩
  · exact ⟨9,R862.data,by decide +kernel,by decide +kernel,by decide +kernel,R862.all⟩
  · exact ⟨12,R863.data,by decide +kernel,by decide +kernel,by decide +kernel,R863.all⟩

end EFL13M33Three.TriFive
