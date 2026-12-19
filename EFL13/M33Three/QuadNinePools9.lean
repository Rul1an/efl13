module
public import EFL13.M33Three.QuadNinePoolY0900
public import EFL13.M33Three.QuadNinePoolY0901
public import EFL13.M33Three.QuadNinePoolY0902
public import EFL13.M33Three.QuadNinePoolY0903
public import EFL13.M33Three.QuadNinePoolY0904
public import EFL13.M33Three.QuadNinePoolY0905
public import EFL13.M33Three.QuadNinePoolY0906
public import EFL13.M33Three.QuadNinePoolY0907
public import EFL13.M33Three.QuadNinePoolY0908
public import EFL13.M33Three.QuadNinePoolY0909
public import EFL13.M33Three.QuadNinePoolY0910
public import EFL13.M33Three.QuadNinePoolY0911
public import EFL13.M33Three.QuadNineBack7
public import EFL13.M33Three.QuadNineStage9Y
@[expose] public section
namespace EFL13M33Three.QuadNine
open LL EFL13Completion Walk8 Fork7
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
theorem Quad.pools9 {F : Finset Line} {L : Line} (S : Quad F L)
    (n : (outer F L).card = 9) : Colorable F := by
  apply S.viaPools n (stage9 S)
  intro t g
  simp only [lev9,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PoolY0900.solved
  · exact PoolY0901.solved
  · exact PoolY0902.solved
  · exact PoolY0903.solved
  · exact PoolY0904.solved
  · exact PoolY0905.solved
  · exact PoolY0906.solved
  · exact PoolY0907.solved
  · exact PoolY0908.solved
  · exact PoolY0909.solved
  · exact PoolY0910.solved
  · exact PoolY0911.solved
end EFL13M33Three.QuadNine
