module
public import EFL13.SixQuad.Case4.Shard0
public import EFL13.SixQuad.Case4.Shard1
public import EFL13.SixQuad.Case4.Shard2
public import EFL13.SixQuad.Case4.Shard3
public import EFL13.SixQuad.Case4.Shard4
public import EFL13.SixQuad.Case4.Shard5
public import EFL13.SixQuad.Case4.Shard6
public import EFL13.SixQuad.Case4.Shard7
public import EFL13.SixQuad.Case4.Shard8
public import EFL13.SixQuad.Case4.Shard9
public import EFL13.SixQuad.Case4.Shard10
public import EFL13.SixQuad.Case4.Shard11
public import EFL13.SixQuad.Case4.Shard12
public import EFL13.SixQuad.Case4.Shard13
public import EFL13.SixQuad.Case4.Shard14
public import EFL13.SixQuad.Case4.Shard15
public import EFL13.SixQuad.Case4.Shard16
public import EFL13.SixQuad.Case4.Shard17
public import EFL13.SixQuad.Case4.Shard18
public import EFL13.SixQuad.Case4.Shard19
public import EFL13.SixQuad.Case4.Shard20
public import EFL13.SixQuad.Case4.Shard21
public import EFL13.SixQuad.Case4.Shard22
public import EFL13.SixQuad.Case4.Shard23
public import EFL13.SixQuad.Case4.Shard24
public import EFL13.SixQuad.Case4.Shard25
public import EFL13.SixQuad.Case4.Shard26
public import EFL13.SixQuad.Case4.Shard27
public import EFL13.SixQuad.Case4.Shard28
@[expose] public section
namespace Case4
open NFKernel
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def allWitnesses : List Witness := ((((witnesses0 ++ (witnesses1 ++ witnesses2)) ++ ((witnesses3 ++ witnesses4) ++ (witnesses5 ++ witnesses6))) ++ ((witnesses7 ++ (witnesses8 ++ witnesses9)) ++ ((witnesses10 ++ witnesses11) ++ (witnesses12 ++ witnesses13)))) ++ (((witnesses14 ++ (witnesses15 ++ witnesses16)) ++ ((witnesses17 ++ witnesses18) ++ (witnesses19 ++ witnesses20))) ++ (((witnesses21 ++ witnesses22) ++ (witnesses23 ++ witnesses24)) ++ ((witnesses25 ++ witnesses26) ++ (witnesses27 ++ witnesses28)))))
theorem partition : ((((parts0 ++ (parts1 ++ parts2)) ++ ((parts3 ++ parts4) ++ (parts5 ++ parts6))) ++ ((parts7 ++ (parts8 ++ parts9)) ++ ((parts10 ++ parts11) ++ (parts12 ++ parts13)))) ++ (((parts14 ++ (parts15 ++ parts16)) ++ ((parts17 ++ parts18) ++ (parts19 ++ parts20))) ++ (((parts21 ++ parts22) ++ (parts23 ++ parts24)) ++ ((parts25 ++ parts26) ++ (parts27 ++ parts28))))) = layers cs := rfl
theorem result : paired (check representativeMasks base) (rows 4 (layers cs)) allWitnesses = true := by
  rw [← partition]
  exact (block_append (block_append (block_append (block_append checked0 (block_append checked1 checked2)) (block_append (block_append checked3 checked4) (block_append checked5 checked6))) (block_append (block_append checked7 (block_append checked8 checked9)) (block_append (block_append checked10 checked11) (block_append checked12 checked13)))) (block_append (block_append (block_append checked14 (block_append checked15 checked16)) (block_append (block_append checked17 checked18) (block_append checked19 checked20))) (block_append (block_append (block_append checked21 checked22) (block_append checked23 checked24)) (block_append (block_append checked25 checked26) (block_append checked27 checked28)))))
end Case4
