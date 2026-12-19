module
public import EFL13.M33Three.DoubleSix.D6N2P0
@[expose] public section
namespace EFL13M33Three.DoubleSix
open EFL13M33Three.TenTwo
theorem stepD6N2 (s : State) (hs : s ∈ layer6_2) : Step s layer6_3 := by
  simp only [layer6_2,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl
  · exact coverss6_2_0
  · exact coverss6_2_1
  · exact coverss6_2_2
end EFL13M33Three.DoubleSix
