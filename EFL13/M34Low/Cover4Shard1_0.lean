module
public import EFL13.M34Low.Cover4Base
@[expose] public section
namespace EFLM34Low
open Finset
namespace EflAux0327
def data4_1_0 : List Candidate4 :=
  [({{0,2},{0,3},{0,4},{0,5},{1,2},{1,3},{1,6},{1,7},{2,3},{2,6},{3,7},{4,5}}, ({{0,2},{1,6},{3,7}},{{0,3},{1,2}},{3,4,5,6,7})),
    ({{0,1},{0,3},{0,4},{0,5},{1,2},{1,3},{1,6},{2,3},{2,6},{2,7},{3,7},{4,5}}, ({{0,1},{2,6},{3,7}},{{0,3},{1,2}},{3,4,5,6,7})),
    ({{0,2},{0,3},{0,4},{0,5},{1,2},{1,3},{1,6},{1,7},{2,3},{2,7},{3,6},{4,5}}, ({{0,2},{1,7},{3,6}},{{0,3},{1,2}},{3,4,5,6,7})),
    ({{0,1},{0,2},{0,4},{0,5},{1,2},{1,3},{1,6},{2,3},{2,7},{3,6},{3,7},{4,5}}, ({{0,1},{2,7},{3,6}},{{0,2},{1,3}},{2,4,5,6,7})),
    ({{0,1},{0,3},{0,4},{0,5},{1,2},{1,3},{1,7},{2,3},{2,6},{2,7},{3,6},{4,5}}, ({{0,1},{2,7},{3,6}},{{0,3},{1,2}},{3,4,5,6,7})),
    ({{0,1},{0,2},{0,4},{0,5},{1,2},{1,3},{1,7},{2,3},{2,6},{3,6},{3,7},{4,5}}, ({{0,1},{2,6},{3,7}},{{0,2},{1,3}},{2,4,5,6,7}))]
end EflAux0327
open EflAux0327 (data4_1_0)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem check4_1_0 :
    ∀ C : ↥(high4.powersetCard 2), ∀ D : ↥(high4.powersetCard 2),
    ∀ H : ↥((high4.powersetCard 2).powersetCard 5),
      hasCert4 data4_1_0 (build4 H.val {{4,5}} {0} {0} C.val D.val) := by decide +kernel

theorem cover4_1_0 {C D : Finset (Fin 8)} {H : Graph4}
    (c : C ∈ high4.powersetCard 2) (d : D ∈ high4.powersetCard 2)
    (h : H ∈ (high4.powersetCard 2).powersetCard 5)
    (bd : degrees4 (build4 H {{4,5}} {0} {0} C D)) :
    ∃ R S X, valid4 (build4 H {{4,5}} {0} {0} C D) R S X := by
  obtain ⟨entry,_,_,cert⟩ := check4_1_0 ⟨C,c⟩ ⟨D,d⟩ ⟨H,h⟩ bd
  exact ⟨entry.2.1,entry.2.2.1,entry.2.2.2,cert⟩
end EFLM34Low
