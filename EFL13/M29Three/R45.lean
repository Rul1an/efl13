module
public import EFL13.M29Three.Rows
@[expose] public section
namespace EFLM29Three.R45
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨simple [(0,4),(0,5),(0,6),(0,7),(0,8),(1,2),(1,3),(1,9),(2,3)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w1 : Witness := ⟨simple [(0,4),(0,2),(0,5),(0,6),(0,7),(1,3),(1,8),(1,9),(2,3)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w2 : Witness := ⟨simple [(0,4),(0,2),(0,5),(0,6),(0,7),(1,2),(1,3),(1,8),(3,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w3 : Witness := ⟨simple [(0,4),(0,2),(0,3),(0,5),(0,6),(1,7),(1,8),(1,9),(2,3)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w4 : Witness := ⟨simple [(0,4),(0,2),(0,3),(0,5),(0,6),(1,2),(1,7),(1,8),(3,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w5 : Witness := ⟨simple [(0,4),(0,2),(0,3),(0,5),(0,6),(1,2),(1,3),(1,7),(8,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w6 : Witness := ⟨simple [(0,4),(0,1),(0,5),(0,6),(0,7),(1,2),(1,8),(2,3),(3,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w7 : Witness := ⟨simple [(0,4),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(2,8),(3,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w8 : Witness := ⟨simple [(0,4),(0,1),(0,5),(0,6),(0,7),(1,2),(1,3),(2,3),(8,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w9 : Witness := ⟨simple [(0,4),(0,1),(0,2),(0,5),(0,6),(1,7),(1,8),(2,3),(3,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w10 : Witness := ⟨simple [(0,4),(0,1),(0,2),(0,5),(0,6),(1,3),(1,7),(2,8),(3,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w11 : Witness := ⟨simple [(0,4),(0,1),(0,2),(0,5),(0,6),(1,3),(1,7),(2,3),(8,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w12 : Witness := ⟨simple [(0,4),(0,1),(0,2),(0,5),(0,6),(1,2),(1,7),(3,8),(3,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w13 : Witness := ⟨simple [(0,4),(0,1),(0,2),(0,5),(0,6),(1,2),(1,3),(3,7),(8,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w14 : Witness := ⟨simple [(0,4),(0,1),(0,2),(0,3),(0,5),(1,6),(1,7),(2,8),(3,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w15 : Witness := ⟨simple [(0,4),(0,1),(0,2),(0,3),(0,5),(1,6),(1,7),(2,3),(8,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w16 : Witness := ⟨simple [(0,4),(0,1),(0,2),(0,3),(0,5),(1,2),(1,6),(3,7),(8,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w17 : Witness := ⟨simple [(0,4),(0,1),(0,2),(0,3),(0,5),(1,2),(1,3),(6,7),(8,9)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def ws : List Witness := [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17]
theorem covers : Root [5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R45
