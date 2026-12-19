module
public import EFL13.M33Three.TriFiveNorm
public import EFL13.M33Three.TriFiveTargets
public import EFL13.M33Three.TriFiveBlock080
public import EFL13.M33Three.TriFiveBlock081
@[expose] public section
namespace EFL13M33Three.TriFive
open NineSplit NineSplit.RiseFive EFL13Geometry EFL13Completion Outside Seven
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def targets10 : Layer := [s8_960,s8_961,s8_962,s8_963,s8_964,s8_965,s8_966,s8_967,s8_968,s8_969,s8_970,s8_971,s8_972,s8_973,s8_974,s8_975,s8_976,s8_977,s8_978,s8_979,s8_980,s8_981,s8_982]
theorem covers10 : ∀ s ∈ targets10, Catalogue8 s := by
  intro s h
  simp only [targets10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨9,R960.data,by decide +kernel,by decide +kernel,by decide +kernel,R960.all⟩
  · exact ⟨11,R961.data,by decide +kernel,by decide +kernel,by decide +kernel,R961.all⟩
  · exact ⟨15,R962.data,by decide +kernel,by decide +kernel,by decide +kernel,R962.all⟩
  · exact ⟨11,R963.data,by decide +kernel,by decide +kernel,by decide +kernel,R963.all⟩
  · exact ⟨13,R964.data,by decide +kernel,by decide +kernel,by decide +kernel,R964.all⟩
  · exact ⟨9,R965.data,by decide +kernel,by decide +kernel,by decide +kernel,R965.all⟩
  · exact ⟨11,R966.data,by decide +kernel,by decide +kernel,by decide +kernel,R966.all⟩
  · exact ⟨12,R967.data,by decide +kernel,by decide +kernel,by decide +kernel,R967.all⟩
  · exact ⟨9,R968.data,by decide +kernel,by decide +kernel,by decide +kernel,R968.all⟩
  · exact ⟨11,R969.data,by decide +kernel,by decide +kernel,by decide +kernel,R969.all⟩
  · exact ⟨8,R970.data,by decide +kernel,by decide +kernel,by decide +kernel,R970.all⟩
  · exact ⟨9,R971.data,by decide +kernel,by decide +kernel,by decide +kernel,R971.all⟩
  · exact ⟨10,R972.data,by decide +kernel,by decide +kernel,by decide +kernel,R972.all⟩
  · exact ⟨11,R973.data,by decide +kernel,by decide +kernel,by decide +kernel,R973.all⟩
  · exact ⟨10,R974.data,by decide +kernel,by decide +kernel,by decide +kernel,R974.all⟩
  · exact ⟨9,R975.data,by decide +kernel,by decide +kernel,by decide +kernel,R975.all⟩
  · exact ⟨9,R976.data,by decide +kernel,by decide +kernel,by decide +kernel,R976.all⟩
  · exact ⟨12,R977.data,by decide +kernel,by decide +kernel,by decide +kernel,R977.all⟩
  · exact ⟨11,R978.data,by decide +kernel,by decide +kernel,by decide +kernel,R978.all⟩
  · exact ⟨10,R979.data,by decide +kernel,by decide +kernel,by decide +kernel,R979.all⟩
  · exact ⟨10,R980.data,by decide +kernel,by decide +kernel,by decide +kernel,R980.all⟩
  · exact ⟨13,R981.data,by decide +kernel,by decide +kernel,by decide +kernel,R981.all⟩
  · exact ⟨10,R982.data,by decide +kernel,by decide +kernel,by decide +kernel,R982.all⟩

end EFL13M33Three.TriFive
