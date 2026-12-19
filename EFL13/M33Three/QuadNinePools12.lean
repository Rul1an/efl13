module
public import EFL13.M33Three.QuadNinePoolY1200
public import EFL13.M33Three.QuadNineBack7
public import EFL13.M33Three.QuadNineStage12Y
@[expose] public section
namespace EFL13M33Three.QuadNine
open LL EFL13Completion Walk8 Fork7
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
theorem Quad.pools12 {F : Finset Line} {L : Line} (S : Quad F L)
    (n : (outer F L).card = 12) : Colorable F := by
  apply S.viaPools n (stage12 S)
  intro t g
  simp only [lev12,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl
  · exact PoolY1200.solved
end EFL13M33Three.QuadNine
