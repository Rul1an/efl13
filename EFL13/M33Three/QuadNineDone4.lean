module
public import EFL13.M33Three.QuadNineK135146Done
public import EFL13.M33Three.QuadNineK135245Done
public import EFL13.M33Three.QuadNineK135167Done
public import EFL13.M33Three.QuadNineK135256Done
public import EFL13.M33Three.QuadNineK156178Done
public import EFL13.M33Three.QuadNineK135246Done
public import EFL13.M33Three.QuadNineK156257Done
public import EFL13.M33Three.QuadNineK135567Done
public import EFL13.M33Three.QuadNineK156357Done
public import EFL13.M33Three.QuadNineK135267Done
public import EFL13.M33Three.QuadNineK156578Done
public import EFL13.M33Three.QuadNineK156278Done
public import EFL13.M33Three.QuadNineK135678Done
public import EFL13.M33Three.QuadNineK156378Done
public import EFL13.M33Three.QuadNineK056135Done
public import EFL13.M33Three.QuadNineK056078Done
public import EFL13.M33Three.QuadNineK056137Done
public import EFL13.M33Three.QuadNineK056178Done
@[expose] public section

namespace EFL13M33Three.QuadNine
open LL Wire4
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem allFourBanks : ∀ t ∈ endpoints, Bank4 t := by
  intro t h
  simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Stripe3.K135146.solved
  · exact Stripe3.K135245.solved
  · exact Stripe3.K135167.solved
  · exact Stripe3.K135256.solved
  · exact Stripe3.K156178.solved
  · exact Stripe3.K135246.solved
  · exact Stripe3.K156257.solved
  · exact Stripe3.K135567.solved
  · exact Stripe3.K156357.solved
  · exact Stripe3.K135267.solved
  · exact Stripe3.K156578.solved
  · exact Stripe3.K156278.solved
  · exact Stripe3.K135678.solved
  · exact Stripe3.K156378.solved
  · exact Stripe3.K056135.solved
  · exact Stripe3.K056078.solved
  · exact Stripe3.K056137.solved
  · exact Stripe3.K056178.solved
theorem Quad.nineteenFour {F : Finset Line} {L : Line} (S : Quad F L)
    (total : EFL13Geometry.count F 3 = 19) (n : (outer F L).card = 4) :
    EFL13Completion.Colorable F := S.byFour4 total n allFourBanks
end EFL13M33Three.QuadNine
