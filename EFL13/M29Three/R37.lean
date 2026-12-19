module
public import EFL13.M29Three.Rows
@[expose] public section
namespace EFLM29Three.R37
open EFLM29Three.Rows
open EFLM36Census (pair_graph)
set_option maxHeartbeats 0
set_option maxRecDepth 32000
private def w0 : Witness := ⟨simple [(0,4),(0,2),(0,3),(0,5),(1,2),(1,3),(1,6),(1,7),(2,3)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w1 : Witness := ⟨simple [(0,4),(0,2),(0,1),(0,5),(1,2),(1,3),(1,6),(2,3),(3,7)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w2 : Witness := ⟨simple [(0,4),(0,2),(0,1),(0,3),(1,2),(1,5),(1,6),(2,3),(3,7)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w3 : Witness := ⟨simple [(0,4),(0,2),(0,1),(0,3),(1,2),(1,3),(1,5),(2,6),(3,7)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def w4 : Witness := ⟨simple [(0,4),(0,2),(0,1),(0,3),(1,2),(1,3),(1,5),(2,3),(6,7)] (by decide +kernel) (by decide +kernel),List.finRange 13⟩
private def ws : List Witness := [w0,w1,w2,w3,w4]
theorem covers : Root [4, 4, 3, 3, 1, 1, 1, 1, 0, 0, 0, 0, 0] := fromTable _ ws (by decide +kernel) (by decide +kernel)
end EFLM29Three.R37
