module
public import EFL13.M33Three.TenLinkedGrowth.D3N0P0

@[expose] public section
namespace EFL13M33Three.TenLinkedGrowth
open EFL13M33Three.TenTwo
theorem stepD3N0 (s : State) (hs : s ∈ layer3_0) : Step s layer3_1 := by
  simp only [layer3_0,List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact coverss3_0_0
end EFL13M33Three.TenLinkedGrowth
