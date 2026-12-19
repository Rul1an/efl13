module
public import EFL13.M29Three.Rows
public import EFL13.M29Three.W27
public import EFL13.M29Three.W28
@[expose] public section
namespace EFLM29Three.R69
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM29Three.W27.edges,pair_graph _ (by decide +kernel),EFLM29Three.W27.all_shapes⟩,[11, 10, 3, 4, 5, 6, 7, 8, 1, 2, 0, 9, 12]⟩
private def w1 : Witness := ⟨⟨EFLM29Three.W28.edges,pair_graph _ (by decide +kernel),EFLM29Three.W28.all_shapes⟩,[11, 0, 3, 4, 5, 6, 7, 8, 1, 9, 2, 10, 12]⟩
private def ws : List Witness := [w0,w1]
theorem covers : Root [6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R69
