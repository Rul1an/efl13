module
public import EFL13.M36Cases.B000
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T000
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g4 : Template := ⟨family EFLM36Cases.B000.p4.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B000.color g rk few EFLM36Cases.B000.p4 (by simp [EFLM36Cases.B000.plans]) eq⟩
def g5 : Template := ⟨family EFLM36Cases.B000.p5.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B000.color g rk few EFLM36Cases.B000.p5 (by simp [EFLM36Cases.B000.plans]) eq⟩
def g6 : Template := ⟨family EFLM36Cases.B000.p6.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B000.color g rk few EFLM36Cases.B000.p6 (by simp [EFLM36Cases.B000.plans]) eq⟩
def g7 : Template := ⟨family EFLM36Cases.B000.p7.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B000.color g rk few EFLM36Cases.B000.p7 (by simp [EFLM36Cases.B000.plans]) eq⟩
def g8 : Template := ⟨family EFLM36Cases.B000.p8.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B000.color g rk few EFLM36Cases.B000.p8 (by simp [EFLM36Cases.B000.plans]) eq⟩
def g9 : Template := ⟨family EFLM36Cases.B000.p9.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B000.color g rk few EFLM36Cases.B000.p9 (by simp [EFLM36Cases.B000.plans]) eq⟩
def g11 : Template := ⟨family EFLM36Cases.B000.p11.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B000.color g rk few EFLM36Cases.B000.p11 (by simp [EFLM36Cases.B000.plans]) eq⟩
def g12 : Template := ⟨family EFLM36Cases.B000.p12.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B000.color g rk few EFLM36Cases.B000.p12 (by simp [EFLM36Cases.B000.plans]) eq⟩
end EFLM36Tree.T000
