module
public import EFL13.SixQuad.Q6Case4.Shard0
public import EFL13.SixQuad.Q6Case4.Shard1
public import EFL13.SixQuad.Q6Case4.Shard2
public import EFL13.SixQuad.Q6Case4.Shard3
public import EFL13.SixQuad.Q6Case4.Shard4
public import EFL13.SixQuad.Q6Case4.Shard5
public import EFL13.SixQuad.Q6Case4.Shard6
public import EFL13.SixQuad.Q6Case4.Shard7
public import EFL13.SixQuad.Q6Case4.Shard8
public import EFL13.SixQuad.Q6Case4.Shard9
public import EFL13.SixQuad.Q6Case4.Shard10
public import EFL13.SixQuad.Q6Case4.Shard11
public import EFL13.SixQuad.Q6Case4.Shard12
public import EFL13.SixQuad.Q6Case4.Shard13
public import EFL13.SixQuad.Q6Case4.Shard14
public import EFL13.SixQuad.Q6Case4.Shard15
public import EFL13.SixQuad.Q6Case4.Shard16
public import EFL13.SixQuad.Q6Case4.Shard17
public import EFL13.SixQuad.Q6Case4.Shard18
public import EFL13.SixQuad.Q6Case4.Shard19
public import EFL13.SixQuad.Q6Case4.Shard20
@[expose] public section
namespace Q6Case4
open NFKernel
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def allWitnesses : List Witness := ((((witnesses0 ++ witnesses1) ++ (witnesses2 ++ (witnesses3 ++ witnesses4))) ++ ((witnesses5 ++ witnesses6) ++ (witnesses7 ++ (witnesses8 ++ witnesses9)))) ++ (((witnesses10 ++ witnesses11) ++ (witnesses12 ++ (witnesses13 ++ witnesses14))) ++ ((witnesses15 ++ (witnesses16 ++ witnesses17)) ++ (witnesses18 ++ (witnesses19 ++ witnesses20)))))
theorem partition : ((((parts0 ++ parts1) ++ (parts2 ++ (parts3 ++ parts4))) ++ ((parts5 ++ parts6) ++ (parts7 ++ (parts8 ++ parts9)))) ++ (((parts10 ++ parts11) ++ (parts12 ++ (parts13 ++ parts14))) ++ ((parts15 ++ (parts16 ++ parts17)) ++ (parts18 ++ (parts19 ++ parts20))))) = layers cs := rfl
theorem result : paired (Q6Kernel.check Q6ModelData.masks bs) (Q6Kernel.rows 4 (layers cs)) allWitnesses = true := by
  rw [← partition]
  exact (Q6Kernel.block_append (Q6Kernel.block_append (Q6Kernel.block_append (Q6Kernel.block_append checked0 checked1) (Q6Kernel.block_append checked2 (Q6Kernel.block_append checked3 checked4))) (Q6Kernel.block_append (Q6Kernel.block_append checked5 checked6) (Q6Kernel.block_append checked7 (Q6Kernel.block_append checked8 checked9)))) (Q6Kernel.block_append (Q6Kernel.block_append (Q6Kernel.block_append checked10 checked11) (Q6Kernel.block_append checked12 (Q6Kernel.block_append checked13 checked14))) (Q6Kernel.block_append (Q6Kernel.block_append checked15 (Q6Kernel.block_append checked16 checked17)) (Q6Kernel.block_append checked18 (Q6Kernel.block_append checked19 checked20)))))
end Q6Case4
