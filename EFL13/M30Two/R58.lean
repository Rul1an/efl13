module
public import EFL13.M30Two.Rows
@[expose] public section
namespace EFLM30Two.R58
open EFLM30Two.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨simple [(1,7),(1,2),(1,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def ws : List Witness := [w0]
theorem covers : Root [6, 4, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM30Two.R58
