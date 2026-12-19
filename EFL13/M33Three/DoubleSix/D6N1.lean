module
public import EFL13.M33Three.DoubleSix.D6N1P0
@[expose] public section
namespace EFL13M33Three.DoubleSix
open EFL13M33Three.TenTwo
theorem stepD6N1 (s : State) (hs : s ∈ layer6_1) : Step s layer6_2 := by
  simp only [layer6_1,List.mem_cons,List.not_mem_nil,or_false] at hs
  subst s
  exact coverss6_1_0
end EFL13M33Three.DoubleSix
