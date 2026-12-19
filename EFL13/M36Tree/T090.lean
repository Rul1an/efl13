module
public import EFL13.M36Cases.B090
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T090
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g729 : Template := ⟨family EFLM36Cases.B090.p729.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B090.color g rk few EFLM36Cases.B090.p729 (by simp [EFLM36Cases.B090.plans]) eq⟩
def g730 : Template := ⟨family EFLM36Cases.B090.p730.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B090.color g rk few EFLM36Cases.B090.p730 (by simp [EFLM36Cases.B090.plans]) eq⟩
def g731 : Template := ⟨family EFLM36Cases.B090.p731.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B090.color g rk few EFLM36Cases.B090.p731 (by simp [EFLM36Cases.B090.plans]) eq⟩
def g732 : Template := ⟨family EFLM36Cases.B090.p732.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B090.color g rk few EFLM36Cases.B090.p732 (by simp [EFLM36Cases.B090.plans]) eq⟩
def g733 : Template := ⟨family EFLM36Cases.B090.p733.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B090.color g rk few EFLM36Cases.B090.p733 (by simp [EFLM36Cases.B090.plans]) eq⟩
def g734 : Template := ⟨family EFLM36Cases.B090.p734.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B090.color g rk few EFLM36Cases.B090.p734 (by simp [EFLM36Cases.B090.plans]) eq⟩
def g735 : Template := ⟨family EFLM36Cases.B090.p735.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B090.color g rk few EFLM36Cases.B090.p735 (by simp [EFLM36Cases.B090.plans]) eq⟩
def g736 : Template := ⟨family EFLM36Cases.B090.p736.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B090.color g rk few EFLM36Cases.B090.p736 (by simp [EFLM36Cases.B090.plans]) eq⟩
end EFLM36Tree.T090
