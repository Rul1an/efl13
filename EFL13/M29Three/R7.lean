module
public import EFL13.M29Three.Rows
@[expose] public section
namespace EFLM29Three.R7
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨simple [(0,5),(0,6),(0,7),(1,8),(1,9),(1,10),(2,3),(2,4),(3,4)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w1 : Witness := ⟨simple [(0,5),(0,6),(0,7),(1,2),(1,8),(1,9),(2,3),(3,4),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w2 : Witness := ⟨simple [(0,5),(0,6),(0,7),(1,2),(1,3),(1,8),(2,9),(3,4),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w3 : Witness := ⟨simple [(0,5),(0,6),(0,7),(1,2),(1,3),(1,8),(2,4),(3,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w4 : Witness := ⟨simple [(0,5),(0,6),(0,7),(1,2),(1,3),(1,8),(2,4),(3,4),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w5 : Witness := ⟨simple [(0,5),(0,6),(0,7),(1,2),(1,3),(1,8),(2,3),(4,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w6 : Witness := ⟨simple [(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,8),(3,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w7 : Witness := ⟨simple [(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,8),(3,4),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w8 : Witness := ⟨simple [(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(2,3),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w9 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,7),(1,8),(1,9),(2,3),(3,4),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w10 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,3),(1,7),(1,8),(2,9),(3,4),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w11 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,3),(1,7),(1,8),(2,4),(3,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w12 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,3),(1,7),(1,8),(2,4),(3,4),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w13 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,3),(1,7),(1,8),(2,3),(4,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w14 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,3),(1,4),(1,7),(2,8),(3,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w15 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,3),(1,4),(1,7),(2,8),(3,4),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w16 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,3),(1,4),(1,7),(2,3),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w17 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,2),(1,7),(1,8),(3,4),(3,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w18 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,2),(1,3),(1,7),(3,8),(4,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w19 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,2),(1,3),(1,7),(3,4),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w20 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,2),(1,3),(1,4),(3,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w21 : Witness := ⟨simple [(0,2),(0,5),(0,6),(1,2),(1,3),(1,4),(3,4),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w22 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,6),(1,7),(1,8),(2,9),(3,4),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w23 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,6),(1,7),(1,8),(2,4),(3,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w24 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,6),(1,7),(1,8),(2,4),(3,4),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w25 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,6),(1,7),(1,8),(2,3),(4,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w26 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,4),(1,6),(1,7),(2,8),(3,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w27 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,4),(1,6),(1,7),(2,8),(3,4),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w28 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,4),(1,6),(1,7),(2,4),(3,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w29 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,4),(1,6),(1,7),(2,3),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w30 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,2),(1,6),(1,7),(3,8),(4,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w31 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,2),(1,6),(1,7),(3,4),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w32 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,2),(1,4),(1,6),(3,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w33 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,2),(1,4),(1,6),(3,4),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w34 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,2),(1,3),(1,6),(4,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w35 : Witness := ⟨simple [(0,2),(0,3),(0,5),(1,2),(1,3),(1,4),(4,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w36 : Witness := ⟨simple [(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(3,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w37 : Witness := ⟨simple [(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,8),(3,4),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w38 : Witness := ⟨simple [(0,2),(0,3),(0,4),(1,5),(1,6),(1,7),(2,3),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w39 : Witness := ⟨simple [(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(3,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w40 : Witness := ⟨simple [(0,2),(0,3),(0,4),(1,2),(1,5),(1,6),(3,4),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w41 : Witness := ⟨simple [(0,2),(0,3),(0,4),(1,2),(1,3),(1,5),(4,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w42 : Witness := ⟨simple [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(5,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w43 : Witness := ⟨simple [(0,1),(0,5),(0,6),(1,7),(1,8),(2,3),(2,9),(3,4),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w44 : Witness := ⟨simple [(0,1),(0,5),(0,6),(1,7),(1,8),(2,3),(2,4),(3,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w45 : Witness := ⟨simple [(0,1),(0,5),(0,6),(1,7),(1,8),(2,3),(2,4),(3,4),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w46 : Witness := ⟨simple [(0,1),(0,5),(0,6),(1,2),(1,7),(2,8),(3,4),(3,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w47 : Witness := ⟨simple [(0,1),(0,5),(0,6),(1,2),(1,7),(2,3),(3,8),(4,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w48 : Witness := ⟨simple [(0,1),(0,5),(0,6),(1,2),(1,7),(2,3),(3,4),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w49 : Witness := ⟨simple [(0,1),(0,5),(0,6),(1,2),(1,3),(2,7),(3,8),(4,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w50 : Witness := ⟨simple [(0,1),(0,5),(0,6),(1,2),(1,3),(2,7),(3,4),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w51 : Witness := ⟨simple [(0,1),(0,5),(0,6),(1,2),(1,3),(2,4),(3,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w52 : Witness := ⟨simple [(0,1),(0,5),(0,6),(1,2),(1,3),(2,4),(3,4),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w53 : Witness := ⟨simple [(0,1),(0,5),(0,6),(1,2),(1,3),(2,3),(4,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w54 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,6),(1,7),(2,8),(3,4),(3,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w55 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,6),(1,7),(2,3),(3,8),(4,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w56 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,6),(1,7),(2,3),(3,4),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w57 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,3),(1,6),(2,7),(3,8),(4,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w58 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,3),(1,6),(2,7),(3,4),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w59 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,3),(1,6),(2,4),(3,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w60 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,3),(1,6),(2,4),(3,4),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w61 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,3),(1,6),(2,3),(4,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w62 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,3),(1,4),(2,6),(3,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w63 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,3),(1,4),(2,6),(3,4),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w64 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,3),(1,4),(2,3),(4,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w65 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,2),(1,6),(3,7),(3,8),(4,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w66 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,2),(1,6),(3,4),(3,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w67 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,2),(1,3),(3,6),(4,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w68 : Witness := ⟨simple [(0,1),(0,2),(0,5),(1,2),(1,3),(3,4),(4,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w69 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,5),(1,6),(2,7),(3,8),(4,9),(4,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w70 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,5),(1,6),(2,7),(3,4),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w71 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,5),(1,6),(2,4),(3,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w72 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,5),(1,6),(2,4),(3,4),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w73 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,5),(1,6),(2,3),(4,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w74 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(3,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w75 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(3,4),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w76 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(3,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w77 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,4),(1,5),(2,3),(4,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w78 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,2),(1,5),(3,6),(4,7),(4,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w79 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,2),(1,5),(3,4),(4,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w80 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(4,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w81 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,2),(1,4),(3,4),(5,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w82 : Witness := ⟨simple [(0,1),(0,2),(0,3),(1,2),(1,3),(4,5),(4,6),(7,8),(9,10)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def ws : List Witness := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19,w20,w21,w22,w23,w24,w25,w26,w27,w28,w29,w30,w31,w32,w33,w34,w35,w36,w37,w38,w39,w40,w41,w42,w43,w44,w45,w46,w47,w48,w49,w50,w51,w52,w53,w54,w55,w56,w57,w58,w59,w60,w61,w62,w63,w64,w65,w66,w67,w68,w69,w70,w71,w72,w73,w74,w75,w76,w77,w78,w79,w80,w81,w82]
theorem covers : Root [3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R7
