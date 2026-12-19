module
public import EFL13.SixQuad.Q6Case5.Shard0
public import EFL13.SixQuad.Q6Case5.Shard1
public import EFL13.SixQuad.Q6Case5.Shard2
public import EFL13.SixQuad.Q6Case5.Shard3
public import EFL13.SixQuad.Q6Case5.Shard4
public import EFL13.SixQuad.Q6Case5.Shard5
public import EFL13.SixQuad.Q6Case5.Shard6
public import EFL13.SixQuad.Q6Case5.Shard7
public import EFL13.SixQuad.Q6Case5.Shard8
public import EFL13.SixQuad.Q6Case5.Shard9
public import EFL13.SixQuad.Q6Case5.Shard10
public import EFL13.SixQuad.Q6Case5.Shard11
public import EFL13.SixQuad.Q6Case5.Shard12
public import EFL13.SixQuad.Q6Case5.Shard13
public import EFL13.SixQuad.Q6Case5.Shard14
public import EFL13.SixQuad.Q6Case5.Shard15
@[expose] public section
namespace Q6Case5
open NFKernel
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def allWitnesses : List Witness := ((((witnesses0 ++ witnesses1) ++ (witnesses2 ++ witnesses3)) ++ ((witnesses4 ++ witnesses5) ++ (witnesses6 ++ witnesses7))) ++ (((witnesses8 ++ witnesses9) ++ (witnesses10 ++ witnesses11)) ++ ((witnesses12 ++ witnesses13) ++ (witnesses14 ++ witnesses15))))
theorem partition : ((((parts0 ++ parts1) ++ (parts2 ++ parts3)) ++ ((parts4 ++ parts5) ++ (parts6 ++ parts7))) ++ (((parts8 ++ parts9) ++ (parts10 ++ parts11)) ++ ((parts12 ++ parts13) ++ (parts14 ++ parts15)))) = layers cs := rfl
theorem result : paired (Q6Kernel.check Q6ModelData.masks bs) (Q6Kernel.rows 5 (layers cs)) allWitnesses = true := by
  rw [← partition]
  exact (Q6Kernel.block_append (Q6Kernel.block_append (Q6Kernel.block_append (Q6Kernel.block_append checked0 checked1) (Q6Kernel.block_append checked2 checked3)) (Q6Kernel.block_append (Q6Kernel.block_append checked4 checked5) (Q6Kernel.block_append checked6 checked7))) (Q6Kernel.block_append (Q6Kernel.block_append (Q6Kernel.block_append checked8 checked9) (Q6Kernel.block_append checked10 checked11)) (Q6Kernel.block_append (Q6Kernel.block_append checked12 checked13) (Q6Kernel.block_append checked14 checked15))))
end Q6Case5
