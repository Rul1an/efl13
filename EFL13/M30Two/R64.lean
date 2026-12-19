module
public import EFL13.M30Two.Rows
public import EFL13.M30Two.G5
public import EFL13.M30Two.G7
public import EFL13.M30Two.G8
@[expose] public section
namespace EFLM30Two.R64
open EFLM30Two.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM30Two.G5.edges,pair_graph _ (by decide +kernel),EFLM30Two.G5.all_shapes⟩,[9, 0, 8, 2, 3, 4, 5, 6, 7, 1, 10, 11, 12]⟩
private def w1 : Witness := ⟨⟨EFLM30Two.G7.edges,pair_graph _ (by decide +kernel),EFLM30Two.G7.all_shapes⟩,[9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]⟩
private def w2 : Witness := ⟨⟨EFLM30Two.G8.edges,pair_graph _ (by decide +kernel),EFLM30Two.G8.all_shapes⟩,[9, 0, 7, 2, 3, 4, 5, 6, 1, 8, 10, 11, 12]⟩
private def ws : List Witness := [w0,w1,w2]
theorem covers : Root [7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM30Two.R64
