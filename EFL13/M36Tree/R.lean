module
public import EFL13.M36.ReserveCases
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.R
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g0 : Template := ⟨family EFLM36Reserved.p0.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Reserved.color g rk few EFLM36Reserved.p0 (by simp [EFLM36Reserved.plans]) eq⟩
def g1 : Template := ⟨family EFLM36Reserved.p1.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Reserved.color g rk few EFLM36Reserved.p1 (by simp [EFLM36Reserved.plans]) eq⟩
def g2 : Template := ⟨family EFLM36Reserved.p2.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Reserved.color g rk few EFLM36Reserved.p2 (by simp [EFLM36Reserved.plans]) eq⟩
def g3 : Template := ⟨family EFLM36Reserved.p3.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Reserved.color g rk few EFLM36Reserved.p3 (by simp [EFLM36Reserved.plans]) eq⟩
def g10 : Template := ⟨family EFLM36Reserved.p10.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Reserved.color g rk few EFLM36Reserved.p10 (by simp [EFLM36Reserved.plans]) eq⟩
def g28 : Template := ⟨family EFLM36Reserved.p28.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Reserved.color g rk few EFLM36Reserved.p28 (by simp [EFLM36Reserved.plans]) eq⟩
def g150 : Template := ⟨family EFLM36Reserved.p150.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Reserved.color g rk few EFLM36Reserved.p150 (by simp [EFLM36Reserved.plans]) eq⟩
def g472 : Template := ⟨family EFLM36Reserved.p472.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Reserved.color g rk few EFLM36Reserved.p472 (by simp [EFLM36Reserved.plans]) eq⟩
def g493 : Template := ⟨family EFLM36Reserved.p493.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Reserved.color g rk few EFLM36Reserved.p493 (by simp [EFLM36Reserved.plans]) eq⟩
end EFLM36Tree.R
