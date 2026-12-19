module
public import EFL13.SixQuad.Case5.Shard0
public import EFL13.SixQuad.Case5.Shard1
public import EFL13.SixQuad.Case5.Shard2
public import EFL13.SixQuad.Case5.Shard3
public import EFL13.SixQuad.Case5.Shard4
public import EFL13.SixQuad.Case5.Shard5
public import EFL13.SixQuad.Case5.Shard6
public import EFL13.SixQuad.Case5.Shard7
public import EFL13.SixQuad.Case5.Shard8
public import EFL13.SixQuad.Case5.Shard9
public import EFL13.SixQuad.Case5.Shard10
public import EFL13.SixQuad.Case5.Shard11
@[expose] public section
namespace Case5
open NFKernel
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def allWitnesses : List Witness := (((witnesses0 ++ (witnesses1 ++ witnesses2)) ++ (witnesses3 ++ (witnesses4 ++ witnesses5))) ++ ((witnesses6 ++ (witnesses7 ++ witnesses8)) ++ (witnesses9 ++ (witnesses10 ++ witnesses11))))
theorem partition : (((parts0 ++ (parts1 ++ parts2)) ++ (parts3 ++ (parts4 ++ parts5))) ++ ((parts6 ++ (parts7 ++ parts8)) ++ (parts9 ++ (parts10 ++ parts11)))) = layers cs := rfl
theorem result : paired (check representativeMasks base) (rows 5 (layers cs)) allWitnesses = true := by
  rw [← partition]
  exact (block_append (block_append (block_append checked0 (block_append checked1 checked2)) (block_append checked3 (block_append checked4 checked5))) (block_append (block_append checked6 (block_append checked7 checked8)) (block_append checked9 (block_append checked10 checked11))))
end Case5
