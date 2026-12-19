module
public import EFL13.M36Cases.B012
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T012
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g102 : Template := ⟨family EFLM36Cases.B012.p102.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B012.color g rk few EFLM36Cases.B012.p102 (by simp [EFLM36Cases.B012.plans]) eq⟩
def g103 : Template := ⟨family EFLM36Cases.B012.p103.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B012.color g rk few EFLM36Cases.B012.p103 (by simp [EFLM36Cases.B012.plans]) eq⟩
def g104 : Template := ⟨family EFLM36Cases.B012.p104.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B012.color g rk few EFLM36Cases.B012.p104 (by simp [EFLM36Cases.B012.plans]) eq⟩
def g105 : Template := ⟨family EFLM36Cases.B012.p105.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B012.color g rk few EFLM36Cases.B012.p105 (by simp [EFLM36Cases.B012.plans]) eq⟩
def g106 : Template := ⟨family EFLM36Cases.B012.p106.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B012.color g rk few EFLM36Cases.B012.p106 (by simp [EFLM36Cases.B012.plans]) eq⟩
def g107 : Template := ⟨family EFLM36Cases.B012.p107.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B012.color g rk few EFLM36Cases.B012.p107 (by simp [EFLM36Cases.B012.plans]) eq⟩
def g108 : Template := ⟨family EFLM36Cases.B012.p108.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B012.color g rk few EFLM36Cases.B012.p108 (by simp [EFLM36Cases.B012.plans]) eq⟩
def g109 : Template := ⟨family EFLM36Cases.B012.p109.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B012.color g rk few EFLM36Cases.B012.p109 (by simp [EFLM36Cases.B012.plans]) eq⟩
end EFLM36Tree.T012
