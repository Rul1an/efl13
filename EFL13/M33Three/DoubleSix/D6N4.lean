module
public import EFL13.M33Three.DoubleSix.D6N4P0
public import EFL13.M33Three.DoubleSix.D6N4P1
@[expose] public section
namespace EFL13M33Three.DoubleSix
open EFL13M33Three.TenTwo
theorem stepD6N4 (s : State) (hs : s ∈ layer6_4) : Step s layer6_5 := by
  simp only [layer6_4,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact coverss6_4_0
  · exact coverss6_4_1
  · exact coverss6_4_2
  · exact coverss6_4_3
  · exact coverss6_4_4
end EFL13M33Three.DoubleSix
