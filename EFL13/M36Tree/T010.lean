module
public import EFL13.M36Cases.B010
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T010
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g86 : Template := ⟨family EFLM36Cases.B010.p86.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B010.color g rk few EFLM36Cases.B010.p86 (by simp [EFLM36Cases.B010.plans]) eq⟩
def g87 : Template := ⟨family EFLM36Cases.B010.p87.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B010.color g rk few EFLM36Cases.B010.p87 (by simp [EFLM36Cases.B010.plans]) eq⟩
def g88 : Template := ⟨family EFLM36Cases.B010.p88.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B010.color g rk few EFLM36Cases.B010.p88 (by simp [EFLM36Cases.B010.plans]) eq⟩
def g89 : Template := ⟨family EFLM36Cases.B010.p89.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B010.color g rk few EFLM36Cases.B010.p89 (by simp [EFLM36Cases.B010.plans]) eq⟩
def g90 : Template := ⟨family EFLM36Cases.B010.p90.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B010.color g rk few EFLM36Cases.B010.p90 (by simp [EFLM36Cases.B010.plans]) eq⟩
def g91 : Template := ⟨family EFLM36Cases.B010.p91.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B010.color g rk few EFLM36Cases.B010.p91 (by simp [EFLM36Cases.B010.plans]) eq⟩
def g92 : Template := ⟨family EFLM36Cases.B010.p92.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B010.color g rk few EFLM36Cases.B010.p92 (by simp [EFLM36Cases.B010.plans]) eq⟩
def g93 : Template := ⟨family EFLM36Cases.B010.p93.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B010.color g rk few EFLM36Cases.B010.p93 (by simp [EFLM36Cases.B010.plans]) eq⟩
end EFLM36Tree.T010
