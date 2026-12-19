module
public import EFL13.M30Two.Rows
public import EFL13.M30Two.G1
public import EFL13.M30Two.G3
@[expose] public section
namespace EFLM30Two.R65
open EFLM30Two.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM30Two.G1.edges,pair_graph _ (by decide +kernel),EFLM30Two.G1.all_shapes⟩,[8, 0, 1, 7, 2, 3, 4, 5, 6, 9, 10, 11, 12]⟩
private def w1 : Witness := ⟨⟨EFLM30Two.G3.edges,pair_graph _ (by decide +kernel),EFLM30Two.G3.all_shapes⟩,[8, 1, 0, 6, 2, 3, 4, 5, 7, 9, 10, 11, 12]⟩
private def w2 : Witness := ⟨⟨EFLM30Two.G3.edges,pair_graph _ (by decide +kernel),EFLM30Two.G3.all_shapes⟩,[8, 0, 6, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12]⟩
private def ws : List Witness := [w0,w1,w2]
theorem covers : Root [7, 2, 2, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM30Two.R65
