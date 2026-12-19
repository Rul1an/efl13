module
public import EFL13.M34Low.Cover4Base
@[expose] public section
namespace EFLM34Low
open Finset
namespace EflAux0331
def data4_2_0 : List Candidate4 :=
  []
end EflAux0331
open EflAux0331 (data4_2_0)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem check4_2_0 :
    ∀ C : ↥(high4.powersetCard 1), ∀ D : ↥(high4.powersetCard 1),
    ∀ H : ↥((high4.powersetCard 2).powersetCard 6),
      hasCert4 data4_2_0 (build4 H.val {{4,5},{6,7}} {0} {0} C.val D.val) := by decide +kernel

theorem cover4_2_0 {C D : Finset (Fin 8)} {H : Graph4}
    (c : C ∈ high4.powersetCard 1) (d : D ∈ high4.powersetCard 1)
    (h : H ∈ (high4.powersetCard 2).powersetCard 6)
    (bd : degrees4 (build4 H {{4,5},{6,7}} {0} {0} C D)) :
    ∃ R S X, valid4 (build4 H {{4,5},{6,7}} {0} {0} C D) R S X := by
  obtain ⟨entry,_,_,cert⟩ := check4_2_0 ⟨C,c⟩ ⟨D,d⟩ ⟨H,h⟩ bd
  exact ⟨entry.2.1,entry.2.2.1,entry.2.2.2,cert⟩
end EFLM34Low
