module
public import EFL13.M29Three.Rows
@[expose] public section
namespace EFLM29Three.R10
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨simple [(0,4),(0,5),(0,6),(1,3),(1,7),(1,8),(2,3),(2,9),(2,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w1 : Witness := ⟨simple [(0,4),(0,5),(0,6),(1,2),(1,7),(1,8),(2,3),(2,9),(3,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w2 : Witness := ⟨simple [(0,4),(0,5),(0,6),(1,2),(1,3),(1,7),(2,8),(2,9),(3,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w3 : Witness := ⟨simple [(0,4),(0,5),(0,6),(1,2),(1,3),(1,7),(2,3),(2,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w4 : Witness := ⟨simple [(0,3),(0,4),(0,5),(1,6),(1,7),(1,8),(2,3),(2,9),(2,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w5 : Witness := ⟨simple [(0,3),(0,4),(0,5),(1,3),(1,6),(1,7),(2,8),(2,9),(2,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w6 : Witness := ⟨simple [(0,3),(0,4),(0,5),(1,2),(1,6),(1,7),(2,8),(2,9),(3,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w7 : Witness := ⟨simple [(0,3),(0,4),(0,5),(1,2),(1,6),(1,7),(2,3),(2,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w8 : Witness := ⟨simple [(0,3),(0,4),(0,5),(1,2),(1,3),(1,6),(2,7),(2,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w9 : Witness := ⟨simple [(0,1),(0,4),(0,5),(1,6),(1,7),(2,3),(2,8),(2,9),(3,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w10 : Witness := ⟨simple [(0,1),(0,4),(0,5),(1,3),(1,6),(2,7),(2,8),(2,9),(3,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w11 : Witness := ⟨simple [(0,1),(0,4),(0,5),(1,3),(1,6),(2,3),(2,7),(2,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w12 : Witness := ⟨simple [(0,1),(0,4),(0,5),(1,2),(1,6),(2,7),(2,8),(3,9),(3,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w13 : Witness := ⟨simple [(0,1),(0,4),(0,5),(1,2),(1,6),(2,3),(2,7),(3,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w14 : Witness := ⟨simple [(0,1),(0,4),(0,5),(1,2),(1,3),(2,6),(2,7),(3,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w15 : Witness := ⟨simple [(0,1),(0,4),(0,5),(1,2),(1,3),(2,3),(2,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w16 : Witness := ⟨simple [(0,1),(0,3),(0,4),(1,5),(1,6),(2,7),(2,8),(2,9),(3,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w17 : Witness := ⟨simple [(0,1),(0,3),(0,4),(1,5),(1,6),(2,3),(2,7),(2,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w18 : Witness := ⟨simple [(0,1),(0,3),(0,4),(1,3),(1,5),(2,6),(2,7),(2,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w19 : Witness := ⟨simple [(0,1),(0,3),(0,4),(1,2),(1,5),(2,6),(2,7),(3,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w20 : Witness := ⟨simple [(0,1),(0,3),(0,4),(1,2),(1,5),(2,3),(2,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w21 : Witness := ⟨simple [(0,1),(0,3),(0,4),(1,2),(1,3),(2,5),(2,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w22 : Witness := ⟨simple [(0,1),(0,2),(0,4),(1,5),(1,6),(2,7),(2,8),(3,9),(3,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w23 : Witness := ⟨simple [(0,1),(0,2),(0,4),(1,5),(1,6),(2,3),(2,7),(3,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w24 : Witness := ⟨simple [(0,1),(0,2),(0,4),(1,3),(1,5),(2,6),(2,7),(3,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w25 : Witness := ⟨simple [(0,1),(0,2),(0,4),(1,3),(1,5),(2,3),(2,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w26 : Witness := ⟨simple [(0,1),(0,2),(0,4),(1,2),(1,5),(2,6),(3,7),(3,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w27 : Witness := ⟨simple [(0,1),(0,2),(0,4),(1,2),(1,5),(2,3),(3,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w28 : Witness := ⟨simple [(0,1),(0,2),(0,4),(1,2),(1,3),(2,5),(3,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w29 : Witness := ⟨simple [(0,1),(0,2),(0,4),(1,2),(1,3),(2,3),(5,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w30 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(2,7),(3,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w31 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(2,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w32 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,3),(1,4),(2,5),(2,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w33 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w34 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(5,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w35 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(5,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def ws : List Witness := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19,w20,w21,w22,w23,w24,w25,w26,w27,w28,w29,w30,w31,w32,w33,w34,w35]
theorem covers : Root [3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R10
