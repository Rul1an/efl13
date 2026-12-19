module
public import EFL13.M36Cases.B031
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T031
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g255 : Template := ⟨family EFLM36Cases.B031.p255.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B031.color g rk few EFLM36Cases.B031.p255 (by simp [EFLM36Cases.B031.plans]) eq⟩
def g256 : Template := ⟨family EFLM36Cases.B031.p256.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B031.color g rk few EFLM36Cases.B031.p256 (by simp [EFLM36Cases.B031.plans]) eq⟩
def g257 : Template := ⟨family EFLM36Cases.B031.p257.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B031.color g rk few EFLM36Cases.B031.p257 (by simp [EFLM36Cases.B031.plans]) eq⟩
def g258 : Template := ⟨family EFLM36Cases.B031.p258.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B031.color g rk few EFLM36Cases.B031.p258 (by simp [EFLM36Cases.B031.plans]) eq⟩
def g259 : Template := ⟨family EFLM36Cases.B031.p259.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B031.color g rk few EFLM36Cases.B031.p259 (by simp [EFLM36Cases.B031.plans]) eq⟩
def g260 : Template := ⟨family EFLM36Cases.B031.p260.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B031.color g rk few EFLM36Cases.B031.p260 (by simp [EFLM36Cases.B031.plans]) eq⟩
def g261 : Template := ⟨family EFLM36Cases.B031.p261.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B031.color g rk few EFLM36Cases.B031.p261 (by simp [EFLM36Cases.B031.plans]) eq⟩
def g262 : Template := ⟨family EFLM36Cases.B031.p262.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B031.color g rk few EFLM36Cases.B031.p262 (by simp [EFLM36Cases.B031.plans]) eq⟩
end EFLM36Tree.T031
