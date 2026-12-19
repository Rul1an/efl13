module
public import EFL13.M34Low.Cover4Shard2_0
public import EFL13.M34Low.Cover4Shard2_1
public import EFL13.M34Low.Cover4Shard2_2
public import EFL13.M34Low.Cover4Shard2_3
@[expose] public section

namespace EFLM34Low
open Finset
theorem cover4_2 {B C D : Finset (Fin 8)} {H : Graph4}
    (b : B ∈ high4.powersetCard 1) (c : C ∈ high4.powersetCard 1)
    (d : D ∈ high4.powersetCard 1)
    (h : H ∈ (high4.powersetCard 2).powersetCard 6)
    (bd : degrees4 (build4 H {{4,5},{6,7}} {0} B C D)) :
    ∃ R S X, valid4 (build4 H {{4,5},{6,7}} {0} B C D) R S X := by
  have eq : high4.powersetCard 1 = ({{0},{1},{2},{3}} : Graph4) := by decide
  rw [eq] at b
  simp only [mem_insert,mem_singleton] at b
  rcases b with rfl|rfl|rfl|rfl
  · exact cover4_2_0 c d h bd
  · exact cover4_2_1 c d h bd
  · exact cover4_2_2 c d h bd
  · exact cover4_2_3 c d h bd
end EFLM34Low
