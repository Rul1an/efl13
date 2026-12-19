module
public import EFL13.M36Cases.B007
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T007
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g62 : Template := ⟨family EFLM36Cases.B007.p62.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B007.color g rk few EFLM36Cases.B007.p62 (by simp [EFLM36Cases.B007.plans]) eq⟩
def g63 : Template := ⟨family EFLM36Cases.B007.p63.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B007.color g rk few EFLM36Cases.B007.p63 (by simp [EFLM36Cases.B007.plans]) eq⟩
def g64 : Template := ⟨family EFLM36Cases.B007.p64.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B007.color g rk few EFLM36Cases.B007.p64 (by simp [EFLM36Cases.B007.plans]) eq⟩
def g65 : Template := ⟨family EFLM36Cases.B007.p65.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B007.color g rk few EFLM36Cases.B007.p65 (by simp [EFLM36Cases.B007.plans]) eq⟩
def g66 : Template := ⟨family EFLM36Cases.B007.p66.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B007.color g rk few EFLM36Cases.B007.p66 (by simp [EFLM36Cases.B007.plans]) eq⟩
def g67 : Template := ⟨family EFLM36Cases.B007.p67.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B007.color g rk few EFLM36Cases.B007.p67 (by simp [EFLM36Cases.B007.plans]) eq⟩
def g68 : Template := ⟨family EFLM36Cases.B007.p68.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B007.color g rk few EFLM36Cases.B007.p68 (by simp [EFLM36Cases.B007.plans]) eq⟩
def g69 : Template := ⟨family EFLM36Cases.B007.p69.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B007.color g rk few EFLM36Cases.B007.p69 (by simp [EFLM36Cases.B007.plans]) eq⟩
end EFLM36Tree.T007
