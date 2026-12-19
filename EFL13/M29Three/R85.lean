module
public import EFL13.M29Three.Rows
public import EFL13.M29Three.W26
@[expose] public section
namespace EFLM29Three.R85
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM29Three.W26.edges,pair_graph _ (by decide +kernel),EFLM29Three.W26.all_shapes⟩,[11, 2, 3, 4, 5, 6, 7, 8, 0, 9, 1, 10, 12]⟩
private def ws : List Witness := [w0]
theorem covers : Root [7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R85
