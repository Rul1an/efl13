module
public import EFL13.M33Three.QuadNinePoolY1100
public import EFL13.M33Three.QuadNineBack7
public import EFL13.M33Three.QuadNineStage11Y
@[expose] public section
namespace EFL13M33Three.QuadNine
open LL EFL13Completion Walk8 Fork7
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
theorem Quad.pools11 {F : Finset Line} {L : Line} (S : Quad F L)
    (n : (outer F L).card = 11) : Colorable F := by
  apply S.viaPools n (stage11 S)
  intro t g
  simp only [lev11,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl
  · exact PoolY1100.solved
end EFL13M33Three.QuadNine
