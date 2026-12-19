module
public import EFL13.M29Three.Rows
@[expose] public section
namespace EFLM29Three.R5
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨simple [(0,3),(0,4),(0,5),(1,6),(1,7),(1,8),(2,9),(2,10),(11,12)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w1 : Witness := ⟨simple [(0,3),(0,4),(0,5),(1,2),(1,6),(1,7),(2,8),(9,10),(11,12)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w2 : Witness := ⟨simple [(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(9,10),(11,12)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w3 : Witness := ⟨simple [(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(7,8),(9,10),(11,12)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w4 : Witness := ⟨simple [(0,1),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(9,10),(11,12)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w5 : Witness := ⟨simple [(0,1),(0,3),(0,4),(1,2),(1,5),(2,6),(7,8),(9,10),(11,12)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w6 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(7,8),(9,10),(11,12)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w7 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,2),(1,4),(5,6),(7,8),(9,10),(11,12)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def ws : List Witness := [w0,w1,w2,w3,w4,w5,w6,w7]
theorem covers : Root [3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R5
