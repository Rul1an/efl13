module
public import EFL13.M33Three.TenTwoGrowth.D5N2P0
public import EFL13.M33Three.TenTwoGrowth.D5N2P1

@[expose] public section
namespace EFL13M33Three.TenTwoGrowth
open EFL13M33Three.TenTwo
theorem stepD5N2 (s : State) (hs : s ∈ layer5_2) : Step s layer5_3 := by
  simp only [layer5_2,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact coverss5_2_0
  · exact coverss5_2_1
  · exact coverss5_2_2
  · exact coverss5_2_3
  · exact coverss5_2_4
end EFL13M33Three.TenTwoGrowth
