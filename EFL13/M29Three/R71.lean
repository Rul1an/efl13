module
public import EFL13.M29Three.Rows
public import EFL13.M29Three.W10
public import EFL13.M29Three.W11
public import EFL13.M29Three.W12
public import EFL13.M29Three.W13
public import EFL13.M29Three.W14
public import EFL13.M29Three.W15
public import EFL13.M29Three.W16
@[expose] public section
namespace EFLM29Three.R71
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM29Three.W14.edges,pair_graph _ (by decide +kernel),EFLM29Three.W14.all_shapes⟩,[9, 0, 7, 8, 1, 2, 3, 4, 5, 6, 10, 11, 12]⟩
private def w1 : Witness := ⟨⟨EFLM29Three.W10.edges,pair_graph _ (by decide +kernel),EFLM29Three.W10.all_shapes⟩,[9, 1, 8, 0, 2, 3, 4, 5, 6, 7, 10, 11, 12]⟩
private def w2 : Witness := ⟨⟨EFLM29Three.W11.edges,pair_graph _ (by decide +kernel),EFLM29Three.W11.all_shapes⟩,[9, 0, 1, 8, 3, 4, 5, 6, 7, 2, 10, 11, 12]⟩
private def w3 : Witness := ⟨⟨EFLM29Three.W11.edges,pair_graph _ (by decide +kernel),EFLM29Three.W11.all_shapes⟩,[9, 1, 0, 8, 3, 4, 5, 6, 7, 2, 10, 11, 12]⟩
private def w4 : Witness := ⟨⟨EFLM29Three.W12.edges,pair_graph _ (by decide +kernel),EFLM29Three.W12.all_shapes⟩,[9, 1, 2, 8, 3, 4, 5, 6, 0, 7, 10, 11, 12]⟩
private def w5 : Witness := ⟨⟨EFLM29Three.W13.edges,pair_graph _ (by decide +kernel),EFLM29Three.W13.all_shapes⟩,[9, 0, 7, 8, 3, 4, 5, 6, 1, 2, 10, 11, 12]⟩
private def w6 : Witness := ⟨⟨EFLM29Three.W15.edges,pair_graph _ (by decide +kernel),EFLM29Three.W15.all_shapes⟩,[9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12]⟩
private def w7 : Witness := ⟨⟨EFLM29Three.W16.edges,pair_graph _ (by decide +kernel),EFLM29Three.W16.all_shapes⟩,[9, 1, 0, 6, 3, 4, 5, 7, 2, 8, 10, 11, 12]⟩
private def w8 : Witness := ⟨⟨EFLM29Three.W16.edges,pair_graph _ (by decide +kernel),EFLM29Three.W16.all_shapes⟩,[9, 0, 6, 1, 3, 4, 5, 7, 2, 8, 10, 11, 12]⟩
private def ws : List Witness := [w0,w1,w2,w3,w4,w5,w6,w7,w8]
theorem covers : Root [6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R71
