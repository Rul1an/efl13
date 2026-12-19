module
public import EFL13.M29Three.Rows
public import EFL13.M29Three.W18
public import EFL13.M29Three.W20
@[expose] public section
namespace EFLM29Three.R86
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM29Three.W18.edges,pair_graph _ (by decide +kernel),EFLM29Three.W18.all_shapes⟩,[10, 9, 2, 3, 4, 5, 6, 7, 8, 0, 1, 11, 12]⟩
private def w1 : Witness := ⟨⟨EFLM29Three.W20.edges,pair_graph _ (by decide +kernel),EFLM29Three.W20.all_shapes⟩,[10, 0, 2, 3, 4, 5, 6, 7, 8, 1, 9, 11, 12]⟩
private def ws : List Witness := [w0,w1]
theorem covers : Root [7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R86
