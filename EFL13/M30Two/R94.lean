module
public import EFL13.M30Two.Rows
@[expose] public section
namespace EFLM30Two.R94
open EFLM30Two.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def ws : List Witness := []
theorem covers : Root [10, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM30Two.R94
