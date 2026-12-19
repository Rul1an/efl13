module
public import EFL13.M33Three.DoubleSix.D6N0P0
@[expose] public section
namespace EFL13M33Three.DoubleSix
open EFL13M33Three.TenTwo
theorem stepD6N0 (s : State) (hs : s ∈ layer6_0) : Step s layer6_1 := by
  simp only [layer6_0,List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact coverss6_0_0
end EFL13M33Three.DoubleSix
