module
public import EFL13.M36Cases.B075
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T075
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g609 : Template := ⟨family EFLM36Cases.B075.p609.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B075.color g rk few EFLM36Cases.B075.p609 (by simp [EFLM36Cases.B075.plans]) eq⟩
def g610 : Template := ⟨family EFLM36Cases.B075.p610.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B075.color g rk few EFLM36Cases.B075.p610 (by simp [EFLM36Cases.B075.plans]) eq⟩
def g611 : Template := ⟨family EFLM36Cases.B075.p611.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B075.color g rk few EFLM36Cases.B075.p611 (by simp [EFLM36Cases.B075.plans]) eq⟩
def g612 : Template := ⟨family EFLM36Cases.B075.p612.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B075.color g rk few EFLM36Cases.B075.p612 (by simp [EFLM36Cases.B075.plans]) eq⟩
def g613 : Template := ⟨family EFLM36Cases.B075.p613.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B075.color g rk few EFLM36Cases.B075.p613 (by simp [EFLM36Cases.B075.plans]) eq⟩
def g614 : Template := ⟨family EFLM36Cases.B075.p614.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B075.color g rk few EFLM36Cases.B075.p614 (by simp [EFLM36Cases.B075.plans]) eq⟩
def g615 : Template := ⟨family EFLM36Cases.B075.p615.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B075.color g rk few EFLM36Cases.B075.p615 (by simp [EFLM36Cases.B075.plans]) eq⟩
def g616 : Template := ⟨family EFLM36Cases.B075.p616.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B075.color g rk few EFLM36Cases.B075.p616 (by simp [EFLM36Cases.B075.plans]) eq⟩
end EFLM36Tree.T075
