module
public import EFL13.M33Three.TenLinkedGrowth.D4N1P0

@[expose] public section
namespace EFL13M33Three.TenLinkedGrowth
open EFL13M33Three.TenTwo
theorem stepD4N1 (s : State) (hs : s ∈ layer4_1) : Step s layer4_2 := by
  simp only [layer4_1,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl
  · exact coverss4_1_0
  · exact coverss4_1_1
  · exact coverss4_1_2
end EFL13M33Three.TenLinkedGrowth
