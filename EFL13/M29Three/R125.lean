module
public import EFL13.M29Three.Rows
@[expose] public section
namespace EFLM29Three.R125
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def ws : List Witness := []
theorem covers : Root [12, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R125
