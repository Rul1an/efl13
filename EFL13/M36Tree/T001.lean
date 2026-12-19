module
public import EFL13.M36Cases.B001
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T001
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g13 : Template := ⟨family EFLM36Cases.B001.p13.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B001.color g rk few EFLM36Cases.B001.p13 (by simp [EFLM36Cases.B001.plans]) eq⟩
def g14 : Template := ⟨family EFLM36Cases.B001.p14.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B001.color g rk few EFLM36Cases.B001.p14 (by simp [EFLM36Cases.B001.plans]) eq⟩
def g15 : Template := ⟨family EFLM36Cases.B001.p15.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B001.color g rk few EFLM36Cases.B001.p15 (by simp [EFLM36Cases.B001.plans]) eq⟩
def g16 : Template := ⟨family EFLM36Cases.B001.p16.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B001.color g rk few EFLM36Cases.B001.p16 (by simp [EFLM36Cases.B001.plans]) eq⟩
def g17 : Template := ⟨family EFLM36Cases.B001.p17.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B001.color g rk few EFLM36Cases.B001.p17 (by simp [EFLM36Cases.B001.plans]) eq⟩
def g18 : Template := ⟨family EFLM36Cases.B001.p18.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B001.color g rk few EFLM36Cases.B001.p18 (by simp [EFLM36Cases.B001.plans]) eq⟩
def g19 : Template := ⟨family EFLM36Cases.B001.p19.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B001.color g rk few EFLM36Cases.B001.p19 (by simp [EFLM36Cases.B001.plans]) eq⟩
def g20 : Template := ⟨family EFLM36Cases.B001.p20.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B001.color g rk few EFLM36Cases.B001.p20 (by simp [EFLM36Cases.B001.plans]) eq⟩
end EFLM36Tree.T001
