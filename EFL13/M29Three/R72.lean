module
public import EFL13.M29Three.Rows
public import EFL13.M29Three.W19
@[expose] public section
namespace EFLM29Three.R72
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM29Three.W19.edges,pair_graph _ (by decide +kernel),EFLM29Three.W19.all_shapes⟩,[10, 9, 3, 4, 5, 6, 7, 8, 0, 1, 2, 11, 12]⟩
private def w1 : Witness := ⟨simple [(1,7),(1,8),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def ws : List Witness := [w0,w1]
theorem covers : Root [6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R72
