module
public import EFL13.M36Cases.B002
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T002
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g21 : Template := ⟨family EFLM36Cases.B002.p21.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B002.color g rk few EFLM36Cases.B002.p21 (by simp [EFLM36Cases.B002.plans]) eq⟩
def g22 : Template := ⟨family EFLM36Cases.B002.p22.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B002.color g rk few EFLM36Cases.B002.p22 (by simp [EFLM36Cases.B002.plans]) eq⟩
def g23 : Template := ⟨family EFLM36Cases.B002.p23.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B002.color g rk few EFLM36Cases.B002.p23 (by simp [EFLM36Cases.B002.plans]) eq⟩
def g24 : Template := ⟨family EFLM36Cases.B002.p24.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B002.color g rk few EFLM36Cases.B002.p24 (by simp [EFLM36Cases.B002.plans]) eq⟩
def g25 : Template := ⟨family EFLM36Cases.B002.p25.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B002.color g rk few EFLM36Cases.B002.p25 (by simp [EFLM36Cases.B002.plans]) eq⟩
def g26 : Template := ⟨family EFLM36Cases.B002.p26.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B002.color g rk few EFLM36Cases.B002.p26 (by simp [EFLM36Cases.B002.plans]) eq⟩
def g27 : Template := ⟨family EFLM36Cases.B002.p27.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B002.color g rk few EFLM36Cases.B002.p27 (by simp [EFLM36Cases.B002.plans]) eq⟩
def g29 : Template := ⟨family EFLM36Cases.B002.p29.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B002.color g rk few EFLM36Cases.B002.p29 (by simp [EFLM36Cases.B002.plans]) eq⟩
end EFLM36Tree.T002
