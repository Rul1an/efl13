module
public import EFL13.M29Three.Rows
public import EFL13.M29Three.W21
public import EFL13.M29Three.W22
public import EFL13.M29Three.W23
public import EFL13.M29Three.W24
public import EFL13.M29Three.W25
@[expose] public section
namespace EFLM29Three.R70
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM29Three.W21.edges,pair_graph _ (by decide +kernel),EFLM29Three.W21.all_shapes⟩,[10, 0, 9, 2, 3, 4, 5, 6, 7, 8, 1, 11, 12]⟩
private def w1 : Witness := ⟨⟨EFLM29Three.W22.edges,pair_graph _ (by decide +kernel),EFLM29Three.W22.all_shapes⟩,[10, 0, 9, 3, 4, 5, 6, 7, 8, 1, 2, 11, 12]⟩
private def w2 : Witness := ⟨⟨EFLM29Three.W23.edges,pair_graph _ (by decide +kernel),EFLM29Three.W23.all_shapes⟩,[10, 1, 9, 3, 4, 5, 6, 7, 2, 0, 8, 11, 12]⟩
private def w3 : Witness := ⟨⟨EFLM29Three.W24.edges,pair_graph _ (by decide +kernel),EFLM29Three.W24.all_shapes⟩,[10, 0, 1, 3, 4, 5, 6, 7, 8, 2, 9, 11, 12]⟩
private def w4 : Witness := ⟨⟨EFLM29Three.W25.edges,pair_graph _ (by decide +kernel),EFLM29Three.W25.all_shapes⟩,[10, 0, 7, 3, 4, 5, 6, 1, 8, 2, 9, 11, 12]⟩
private def ws : List Witness := [w0,w1,w2,w3,w4]
theorem covers : Root [6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R70
