module
public import EFL13.M33Three.TenLinkedGrowth.D5N0P0

@[expose] public section
namespace EFL13M33Three.TenLinkedGrowth
open EFL13M33Three.TenTwo
theorem stepD5N0 (s : State) (hs : s ∈ layer5_0) : Step s layer5_1 := by
  simp only [layer5_0,List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact coverss5_0_0
end EFL13M33Three.TenLinkedGrowth
