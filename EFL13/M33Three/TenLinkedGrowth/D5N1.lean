module
public import EFL13.M33Three.TenLinkedGrowth.D5N1P0

@[expose] public section
namespace EFL13M33Three.TenLinkedGrowth
open EFL13M33Three.TenTwo
theorem stepD5N1 (s : State) (hs : s ∈ layer5_1) : Step s layer5_2 := by
  simp only [layer5_1,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl
  · exact coverss5_1_0
  · exact coverss5_1_1
  · exact coverss5_1_2
end EFL13M33Three.TenLinkedGrowth
