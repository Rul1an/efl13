module
public import EFL13.M33Three.QuadNinePoolY0800
public import EFL13.M33Three.QuadNinePoolY0801
public import EFL13.M33Three.QuadNinePoolY0802
public import EFL13.M33Three.QuadNinePoolY0803
public import EFL13.M33Three.QuadNinePoolY0804
public import EFL13.M33Three.QuadNinePoolY0805
public import EFL13.M33Three.QuadNinePoolY0806
public import EFL13.M33Three.QuadNinePoolY0807
public import EFL13.M33Three.QuadNinePoolY0808
public import EFL13.M33Three.QuadNinePoolY0809
public import EFL13.M33Three.QuadNinePoolY0810
public import EFL13.M33Three.QuadNinePoolY0811
public import EFL13.M33Three.QuadNinePoolY0812
public import EFL13.M33Three.QuadNinePoolY0813
public import EFL13.M33Three.QuadNinePoolY0814
public import EFL13.M33Three.QuadNinePoolY0815
public import EFL13.M33Three.QuadNinePoolY0816
public import EFL13.M33Three.QuadNinePoolY0817
public import EFL13.M33Three.QuadNinePoolY0818
public import EFL13.M33Three.QuadNinePoolY0819
public import EFL13.M33Three.QuadNinePoolY0820
public import EFL13.M33Three.QuadNinePoolY0821
public import EFL13.M33Three.QuadNinePoolY0822
public import EFL13.M33Three.QuadNinePoolY0823
public import EFL13.M33Three.QuadNinePoolY0824
public import EFL13.M33Three.QuadNinePoolY0825
public import EFL13.M33Three.QuadNinePoolY0826
public import EFL13.M33Three.QuadNinePoolY0827
public import EFL13.M33Three.QuadNinePoolY0828
public import EFL13.M33Three.QuadNinePoolY0829
public import EFL13.M33Three.QuadNinePoolY0830
public import EFL13.M33Three.QuadNineBack7
public import EFL13.M33Three.QuadNineStage8Y
@[expose] public section
namespace EFL13M33Three.QuadNine
open LL EFL13Completion Walk8 Fork7
open EFL13M33Three.Vacancy (outer)
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
theorem Quad.pools8 {F : Finset Line} {L : Line} (S : Quad F L)
    (n : (outer F L).card = 8) : Colorable F := by
  apply S.viaPools n (stage8 S)
  intro t g
  simp only [lev8,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact PoolY0800.solved
  · exact PoolY0801.solved
  · exact PoolY0802.solved
  · exact PoolY0803.solved
  · exact PoolY0804.solved
  · exact PoolY0805.solved
  · exact PoolY0806.solved
  · exact PoolY0807.solved
  · exact PoolY0808.solved
  · exact PoolY0809.solved
  · exact PoolY0810.solved
  · exact PoolY0811.solved
  · exact PoolY0812.solved
  · exact PoolY0813.solved
  · exact PoolY0814.solved
  · exact PoolY0815.solved
  · exact PoolY0816.solved
  · exact PoolY0817.solved
  · exact PoolY0818.solved
  · exact PoolY0819.solved
  · exact PoolY0820.solved
  · exact PoolY0821.solved
  · exact PoolY0822.solved
  · exact PoolY0823.solved
  · exact PoolY0824.solved
  · exact PoolY0825.solved
  · exact PoolY0826.solved
  · exact PoolY0827.solved
  · exact PoolY0828.solved
  · exact PoolY0829.solved
  · exact PoolY0830.solved
end EFL13M33Three.QuadNine
