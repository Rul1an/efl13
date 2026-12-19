module
public import EFL13.M36Cases.B011
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T011
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g94 : Template := ⟨family EFLM36Cases.B011.p94.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B011.color g rk few EFLM36Cases.B011.p94 (by simp [EFLM36Cases.B011.plans]) eq⟩
def g95 : Template := ⟨family EFLM36Cases.B011.p95.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B011.color g rk few EFLM36Cases.B011.p95 (by simp [EFLM36Cases.B011.plans]) eq⟩
def g96 : Template := ⟨family EFLM36Cases.B011.p96.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B011.color g rk few EFLM36Cases.B011.p96 (by simp [EFLM36Cases.B011.plans]) eq⟩
def g97 : Template := ⟨family EFLM36Cases.B011.p97.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B011.color g rk few EFLM36Cases.B011.p97 (by simp [EFLM36Cases.B011.plans]) eq⟩
def g98 : Template := ⟨family EFLM36Cases.B011.p98.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B011.color g rk few EFLM36Cases.B011.p98 (by simp [EFLM36Cases.B011.plans]) eq⟩
def g99 : Template := ⟨family EFLM36Cases.B011.p99.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B011.color g rk few EFLM36Cases.B011.p99 (by simp [EFLM36Cases.B011.plans]) eq⟩
def g100 : Template := ⟨family EFLM36Cases.B011.p100.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B011.color g rk few EFLM36Cases.B011.p100 (by simp [EFLM36Cases.B011.plans]) eq⟩
def g101 : Template := ⟨family EFLM36Cases.B011.p101.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B011.color g rk few EFLM36Cases.B011.p101 (by simp [EFLM36Cases.B011.plans]) eq⟩
end EFLM36Tree.T011
