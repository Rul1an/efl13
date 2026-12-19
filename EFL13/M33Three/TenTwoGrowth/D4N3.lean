module
public import EFL13.M33Three.TenTwoGrowth.D4N3P0
public import EFL13.M33Three.TenTwoGrowth.D4N3P1
public import EFL13.M33Three.TenTwoGrowth.D4N3P2
public import EFL13.M33Three.TenTwoGrowth.D4N3P3
public import EFL13.M33Three.TenTwoGrowth.D4N3P4

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13M33Three.TenTwo
theorem stepD4N3 (s : State) (hs : s ∈ layer4_3) : Step s layer4_4 := by
  simp only [layer4_3,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact coverss4_3_0
  · exact coverss4_3_1
  · exact coverss4_3_2
  · exact coverss4_3_3
  · exact coverss4_3_4
  · exact coverss4_3_5
  · exact coverss4_3_6
  · exact coverss4_3_7
  · exact coverss4_3_8
  · exact coverss4_3_9
  · exact coverss4_3_10
  · exact coverss4_3_11
  · exact coverss4_3_12
  · exact coverss4_3_13
  · exact coverss4_3_14
  · exact coverss4_3_15
  · exact coverss4_3_16
  · exact coverss4_3_17
end EFL13M33Three.TenTwoGrowth
