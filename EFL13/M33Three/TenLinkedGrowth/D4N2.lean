module
public import EFL13.M33Three.TenLinkedGrowth.D4N2P0
public import EFL13.M33Three.TenLinkedGrowth.D4N2P1
public import EFL13.M33Three.TenLinkedGrowth.D4N2P2

@[expose] public section
namespace EFL13M33Three.TenLinkedGrowth
open EFL13M33Three.TenTwo
theorem stepD4N2 (s : State) (hs : s ∈ layer4_2) : Step s layer4_3 := by
  simp only [layer4_2,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact coverss4_2_0
  · exact coverss4_2_1
  · exact coverss4_2_2
  · exact coverss4_2_3
  · exact coverss4_2_4
  · exact coverss4_2_5
  · exact coverss4_2_6
  · exact coverss4_2_7
  · exact coverss4_2_8
end EFL13M33Three.TenLinkedGrowth
