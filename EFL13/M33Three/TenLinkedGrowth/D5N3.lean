module
public import EFL13.M33Three.TenLinkedGrowth.D5N3P0
public import EFL13.M33Three.TenLinkedGrowth.D5N3P1
public import EFL13.M33Three.TenLinkedGrowth.D5N3P2
public import EFL13.M33Three.TenLinkedGrowth.D5N3P3

@[expose] public section
namespace EFL13M33Three.TenLinkedGrowth
open EFL13M33Three.TenTwo
theorem stepD5N3 (s : State) (hs : s ∈ layer5_3) : Step s layer5_4 := by
  simp only [layer5_3,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact coverss5_3_0
  · exact coverss5_3_1
  · exact coverss5_3_2
  · exact coverss5_3_3
  · exact coverss5_3_4
  · exact coverss5_3_5
  · exact coverss5_3_6
  · exact coverss5_3_7
  · exact coverss5_3_8
  · exact coverss5_3_9
  · exact coverss5_3_10
  · exact coverss5_3_11
  · exact coverss5_3_12
  · exact coverss5_3_13
end EFL13M33Three.TenLinkedGrowth
