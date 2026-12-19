module
public import EFL13.M33Three.TenLinkedGrowth.D4N0P0

@[expose] public section
namespace EFL13M33Three.TenLinkedGrowth
open EFL13M33Three.TenTwo
theorem stepD4N0 (s : State) (hs : s ∈ layer4_0) : Step s layer4_1 := by
  simp only [layer4_0,List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact coverss4_0_0
end EFL13M33Three.TenLinkedGrowth
