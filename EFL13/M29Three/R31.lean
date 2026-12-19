module
public import EFL13.M29Three.Rows
@[expose] public section
namespace EFLM29Three.R31
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,6),(1,3),(1,4),(2,3),(2,4),(3,4)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w1 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,3),(1,4),(1,6),(2,3),(2,4),(3,4)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w2 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,3),(1,2),(1,4),(2,4),(3,4),(3,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w3 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(3,4),(4,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w4 : Witness := ⟨simple [(0,5),(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,4),(4,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w5 : Witness := ⟨simple [(1,5),(0,1),(0,2),(0,3),(0,4),(1,6),(2,3),(2,4),(3,4)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w6 : Witness := ⟨simple [(1,2),(0,1),(0,2),(0,3),(0,4),(1,5),(2,3),(3,4),(4,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w7 : Witness := ⟨simple [(1,2),(0,1),(0,2),(0,3),(0,4),(1,3),(2,5),(3,4),(4,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w8 : Witness := ⟨simple [(1,2),(0,1),(0,2),(0,3),(0,4),(1,3),(2,4),(3,5),(4,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w9 : Witness := ⟨simple [(1,2),(0,1),(0,2),(0,3),(0,4),(1,3),(2,4),(3,4),(5,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w10 : Witness := ⟨simple [(1,2),(0,1),(0,2),(0,3),(0,4),(1,3),(2,3),(4,5),(4,6)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def ws : List Witness := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10]
theorem covers : Root [4, 3, 3, 3, 3, 1, 1, 0, 0, 0, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R31
