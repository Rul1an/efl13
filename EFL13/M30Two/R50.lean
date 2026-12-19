module
public import EFL13.M30Two.Rows
public import EFL13.M30Two.G16
public import EFL13.M30Two.G17
public import EFL13.M30Two.G18
public import EFL13.M30Two.G19
public import EFL13.M30Two.G20
@[expose] public section
namespace EFLM30Two.R50
open EFLM30Two.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM30Two.G16.edges,pair_graph _ (by decide +kernel),EFLM30Two.G16.all_shapes⟩,[10, 0, 9, 2, 3, 4, 5, 6, 7, 8, 1, 11, 12]⟩
private def w1 : Witness := ⟨⟨EFLM30Two.G17.edges,pair_graph _ (by decide +kernel),EFLM30Two.G17.all_shapes⟩,[10, 0, 9, 3, 4, 5, 6, 7, 8, 1, 2, 11, 12]⟩
private def w2 : Witness := ⟨⟨EFLM30Two.G18.edges,pair_graph _ (by decide +kernel),EFLM30Two.G18.all_shapes⟩,[10, 1, 9, 3, 4, 5, 6, 7, 2, 0, 8, 11, 12]⟩
private def w3 : Witness := ⟨⟨EFLM30Two.G19.edges,pair_graph _ (by decide +kernel),EFLM30Two.G19.all_shapes⟩,[10, 0, 1, 3, 4, 5, 6, 7, 8, 2, 9, 11, 12]⟩
private def w4 : Witness := ⟨⟨EFLM30Two.G20.edges,pair_graph _ (by decide +kernel),EFLM30Two.G20.all_shapes⟩,[10, 0, 7, 3, 4, 5, 6, 1, 8, 2, 9, 11, 12]⟩
private def ws : List Witness := [w0,w1,w2,w3,w4]
theorem covers : Root [6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM30Two.R50
