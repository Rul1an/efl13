module
public import EFL13.M36Cases.B013
public import EFL13.M36Census.Batch
@[expose] public section

namespace EFLM36Tree.T013
open EFLM36Census EFLM34Overlap
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def g110 : Template := ⟨family EFLM36Cases.B013.p110.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B013.color g rk few EFLM36Cases.B013.p110 (by simp [EFLM36Cases.B013.plans]) eq⟩
def g111 : Template := ⟨family EFLM36Cases.B013.p111.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B013.color g rk few EFLM36Cases.B013.p111 (by simp [EFLM36Cases.B013.plans]) eq⟩
def g112 : Template := ⟨family EFLM36Cases.B013.p112.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B013.color g rk few EFLM36Cases.B013.p112 (by simp [EFLM36Cases.B013.plans]) eq⟩
def g113 : Template := ⟨family EFLM36Cases.B013.p113.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B013.color g rk few EFLM36Cases.B013.p113 (by simp [EFLM36Cases.B013.plans]) eq⟩
def g114 : Template := ⟨family EFLM36Cases.B013.p114.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B013.color g rk few EFLM36Cases.B013.p114 (by simp [EFLM36Cases.B013.plans]) eq⟩
def g115 : Template := ⟨family EFLM36Cases.B013.p115.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B013.color g rk few EFLM36Cases.B013.p115 (by simp [EFLM36Cases.B013.plans]) eq⟩
def g116 : Template := ⟨family EFLM36Cases.B013.p116.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B013.color g rk few EFLM36Cases.B013.p116 (by simp [EFLM36Cases.B013.plans]) eq⟩
def g117 : Template := ⟨family EFLM36Cases.B013.p117.edges, pair_graph _ (by decide), fun g rk few eq => EFLM36Cases.B013.color g rk few EFLM36Cases.B013.p117 (by simp [EFLM36Cases.B013.plans]) eq⟩
end EFLM36Tree.T013
