module
public import EFL13.M36Cases.B006
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T006
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g54 : Template := ⟨family EFLM36Cases.B006.p54.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B006.color g rk few EFLM36Cases.B006.p54 (by simp [EFLM36Cases.B006.plans]) eq⟩
def g55 : Template := ⟨family EFLM36Cases.B006.p55.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B006.color g rk few EFLM36Cases.B006.p55 (by simp [EFLM36Cases.B006.plans]) eq⟩
def g56 : Template := ⟨family EFLM36Cases.B006.p56.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B006.color g rk few EFLM36Cases.B006.p56 (by simp [EFLM36Cases.B006.plans]) eq⟩
def g57 : Template := ⟨family EFLM36Cases.B006.p57.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B006.color g rk few EFLM36Cases.B006.p57 (by simp [EFLM36Cases.B006.plans]) eq⟩
def g58 : Template := ⟨family EFLM36Cases.B006.p58.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B006.color g rk few EFLM36Cases.B006.p58 (by simp [EFLM36Cases.B006.plans]) eq⟩
def g59 : Template := ⟨family EFLM36Cases.B006.p59.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B006.color g rk few EFLM36Cases.B006.p59 (by simp [EFLM36Cases.B006.plans]) eq⟩
def g60 : Template := ⟨family EFLM36Cases.B006.p60.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B006.color g rk few EFLM36Cases.B006.p60 (by simp [EFLM36Cases.B006.plans]) eq⟩
def g61 : Template := ⟨family EFLM36Cases.B006.p61.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B006.color g rk few EFLM36Cases.B006.p61 (by simp [EFLM36Cases.B006.plans]) eq⟩
end EFLM36Tree.T006
