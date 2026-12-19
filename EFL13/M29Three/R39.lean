module
public import EFL13.M29Three.Rows
@[expose] public section
namespace EFLM29Three.R39
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨simple [(0,2),(0,3),(0,4),(0,5),(0,6),(1,7),(1,8),(9,10),(11,12)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w1 : Witness := ⟨simple [(0,2),(0,1),(0,3),(0,4),(0,5),(1,6),(7,8),(9,10),(11,12)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def ws : List Witness := [w0,w1]
theorem covers : Root [5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R39
