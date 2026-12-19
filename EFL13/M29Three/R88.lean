module
public import EFL13.M29Three.Rows
public import EFL13.M29Three.W01
public import EFL13.M29Three.W03
@[expose] public section
namespace EFLM29Three.R88
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM29Three.W01.edges,pair_graph _ (by decide +kernel),EFLM29Three.W01.all_shapes⟩,[8, 0, 1, 7, 2, 3, 4, 5, 6, 9, 10, 11, 12]⟩
private def w1 : Witness := ⟨⟨EFLM29Three.W03.edges,pair_graph _ (by decide +kernel),EFLM29Three.W03.all_shapes⟩,[8, 1, 0, 6, 2, 3, 4, 5, 7, 9, 10, 11, 12]⟩
private def w2 : Witness := ⟨⟨EFLM29Three.W03.edges,pair_graph _ (by decide +kernel),EFLM29Three.W03.all_shapes⟩,[8, 0, 6, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12]⟩
private def ws : List Witness := [w0,w1,w2]
theorem covers : Root [7, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R88
