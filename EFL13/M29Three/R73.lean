module
public import EFL13.M29Three.Rows
public import EFL13.M29Three.W07
@[expose] public section
namespace EFLM29Three.R73
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨⟨EFLM29Three.W07.edges,pair_graph _ (by decide +kernel),EFLM29Three.W07.all_shapes⟩,[9, 8, 0, 3, 4, 5, 6, 7, 1, 2, 10, 11, 12]⟩
private def w1 : Witness := ⟨simple [(1,2),(1,8),(0,1),(0,3),(0,4),(0,5),(0,6),(0,7),(2,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w2 : Witness := ⟨simple [(1,7),(1,8),(0,1),(0,3),(0,2),(0,4),(0,5),(0,6),(2,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w3 : Witness := ⟨simple [(1,2),(1,7),(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(8,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def ws : List Witness := [w0,w1,w2,w3]
theorem covers : Root [6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R73
