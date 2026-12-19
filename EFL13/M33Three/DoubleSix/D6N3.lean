module
public import EFL13.M33Three.DoubleSix.D6N3P0
@[expose] public section
namespace EFL13M33Three.DoubleSix
open EFL13M33Three.TenTwo
theorem stepD6N3 (s : State) (hs : s ∈ layer6_3) : Step s layer6_4 := by
  simp only [layer6_3,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact coverss6_3_0
  · exact coverss6_3_1
  · exact coverss6_3_2
  · exact coverss6_3_3
end EFL13M33Three.DoubleSix
