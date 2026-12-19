module
public import EFL13.M29Three.Rows
@[expose] public section
namespace EFLM29Three.R51
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,4),(0,6),(1,2),(1,3),(2,3),(3,4)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w1 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,3),(0,6),(1,2),(1,4),(2,3),(3,4)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w2 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,3),(0,6),(1,2),(1,3),(2,4),(3,4)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w3 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,3),(0,4),(1,2),(1,6),(2,3),(3,4)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w4 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,3),(0,4),(1,2),(1,4),(2,3),(3,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w5 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,6),(3,4)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w6 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,4),(3,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w7 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,3),(4,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def ws : List Witness := [w0,w1,w2,w3,w4,w5,w6,w7]
theorem covers : Root [5, 3, 3, 3, 2, 1, 1, 0, 0, 0, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R51
