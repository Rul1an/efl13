module
public import EFL13.M34Low.Cover4Base
@[expose] public section
namespace EFLM34Low
open Finset
namespace EflAux0338
def data4_3_3 : List Candidate4 :=
  [({{0,1},{0,2},{0,3},{0,6},{1,2},{1,3},{1,7},{2,3},{2,7},{3,5},{4,5},{4,6}}, ({{0,1},{2,3}},{{0,3},{1,2}},{1,2,5,6})),
    ({{0,1},{0,2},{0,3},{0,7},{1,2},{1,3},{1,6},{2,3},{2,7},{3,5},{4,5},{4,6}}, ({{0,1},{2,3}},{{0,2},{1,3}},{1,3,7})),
    ({{0,1},{0,2},{0,3},{0,7},{1,2},{1,3},{1,7},{2,3},{2,6},{3,5},{4,5},{4,6}}, ({{0,1},{2,3}},{{0,2},{1,3}},{2,3,7}))]
end EflAux0338
open EflAux0338 (data4_3_3)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem check4_3_3 :
    ∀ C : ↥(high4.powersetCard 1), ∀ D : ↥(high4.powersetCard 2),
    ∀ H : ↥((high4.powersetCard 2).powersetCard 6),
      hasCert4 data4_3_3 (build4 H.val {{4,5},{4,6}} ∅ {3} C.val D.val) := by decide +kernel

theorem cover4_3_3 {C D : Finset (Fin 8)} {H : Graph4}
    (c : C ∈ high4.powersetCard 1) (d : D ∈ high4.powersetCard 2)
    (h : H ∈ (high4.powersetCard 2).powersetCard 6)
    (bd : degrees4 (build4 H {{4,5},{4,6}} ∅ {3} C D)) :
    ∃ R S X, valid4 (build4 H {{4,5},{4,6}} ∅ {3} C D) R S X := by
  obtain ⟨entry,_,_,cert⟩ := check4_3_3 ⟨C,c⟩ ⟨D,d⟩ ⟨H,h⟩ bd
  exact ⟨entry.2.1,entry.2.2.1,entry.2.2.2,cert⟩
end EFLM34Low
