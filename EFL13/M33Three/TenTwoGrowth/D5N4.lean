module
public import EFL13.M33Three.TenTwoGrowth.D5N4P0
public import EFL13.M33Three.TenTwoGrowth.D5N4P1
public import EFL13.M33Three.TenTwoGrowth.D5N4P2

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13M33Three.TenTwo
theorem stepD5N4 (s : State) (hs : s ∈ layer5_4) : Step s layer5_5 := by
  simp only [layer5_4,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact coverss5_4_0
  · exact coverss5_4_1
  · exact coverss5_4_2
  · exact coverss5_4_3
  · exact coverss5_4_4
  · exact coverss5_4_5
  · exact coverss5_4_6
  · exact coverss5_4_7
  · exact coverss5_4_8
  · exact coverss5_4_9
  · exact coverss5_4_10
  · exact coverss5_4_11
end EFL13M33Three.TenTwoGrowth
