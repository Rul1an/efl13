module
public import EFL13.M33Three.TenLinkedGrowth.D3N1P0

@[expose] public section
namespace EFL13M33Three.TenLinkedGrowth
open EFL13M33Three.TenTwo
theorem stepD3N1 (s : State) (hs : s ∈ layer3_1) : Step s layer3_2 := by
  simp only [layer3_1,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl
  · exact coverss3_1_0
  · exact coverss3_1_1
  · exact coverss3_1_2
end EFL13M33Three.TenLinkedGrowth
