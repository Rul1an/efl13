module
public import EFL13.M36Cases.B003
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T003
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g30 : Template := ⟨family EFLM36Cases.B003.p30.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B003.color g rk few EFLM36Cases.B003.p30 (by simp [EFLM36Cases.B003.plans]) eq⟩
def g31 : Template := ⟨family EFLM36Cases.B003.p31.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B003.color g rk few EFLM36Cases.B003.p31 (by simp [EFLM36Cases.B003.plans]) eq⟩
def g32 : Template := ⟨family EFLM36Cases.B003.p32.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B003.color g rk few EFLM36Cases.B003.p32 (by simp [EFLM36Cases.B003.plans]) eq⟩
def g33 : Template := ⟨family EFLM36Cases.B003.p33.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B003.color g rk few EFLM36Cases.B003.p33 (by simp [EFLM36Cases.B003.plans]) eq⟩
def g34 : Template := ⟨family EFLM36Cases.B003.p34.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B003.color g rk few EFLM36Cases.B003.p34 (by simp [EFLM36Cases.B003.plans]) eq⟩
def g35 : Template := ⟨family EFLM36Cases.B003.p35.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B003.color g rk few EFLM36Cases.B003.p35 (by simp [EFLM36Cases.B003.plans]) eq⟩
def g36 : Template := ⟨family EFLM36Cases.B003.p36.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B003.color g rk few EFLM36Cases.B003.p36 (by simp [EFLM36Cases.B003.plans]) eq⟩
def g37 : Template := ⟨family EFLM36Cases.B003.p37.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B003.color g rk few EFLM36Cases.B003.p37 (by simp [EFLM36Cases.B003.plans]) eq⟩
end EFLM36Tree.T003
