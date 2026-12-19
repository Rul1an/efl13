module
public import EFL13.M30Two.Rows
public import EFL13.M30Two.G4
@[expose] public section
namespace EFLM30Two.R79
open EFLM30Two.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM30Two.G4.edges,pair_graph _ (by decide +kernel),EFLM30Two.G4.all_shapes⟩,[9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]⟩
private def ws : List Witness := [w0]
theorem covers : Root [8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM30Two.R79
