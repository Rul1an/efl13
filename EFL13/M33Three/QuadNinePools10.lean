module
public import EFL13.M33Three.QuadNinePoolY1000
public import EFL13.M33Three.QuadNinePoolY1001
public import EFL13.M33Three.QuadNinePoolY1002
public import EFL13.M33Three.QuadNinePoolY1003
public import EFL13.M33Three.QuadNineBack7
public import EFL13.M33Three.QuadNineStage10Y
@[expose] public section
namespace EFL13M33Three.QuadNine
open LL EFL13Completion Walk8 Fork7
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
theorem Quad.pools10 {F : Finset Line} {L : Line} (S : Quad F L)
    (n : (outer F L).card = 10) : Colorable F := by
  apply S.viaPools n (stage10 S)
  intro t g
  simp only [lev10,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl | rfl | rfl | rfl
  · exact PoolY1000.solved
  · exact PoolY1001.solved
  · exact PoolY1002.solved
  · exact PoolY1003.solved
end EFL13M33Three.QuadNine
