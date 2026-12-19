module
public import EFL13.M34Low.Cover4Shard1_0
public import EFL13.M34Low.Cover4Shard1_1
public import EFL13.M34Low.Cover4Shard1_2
public import EFL13.M34Low.Cover4Shard1_3
@[expose] public section

namespace EFLM34Low
open Finset
theorem cover4_1 {B C D : Finset (Fin 8)} {H : Graph4}
    (b : B ∈ high4.powersetCard 1) (c : C ∈ high4.powersetCard 2)
    (d : D ∈ high4.powersetCard 2)
    (h : H ∈ (high4.powersetCard 2).powersetCard 5)
    (bd : degrees4 (build4 H {{4,5}} {0} B C D)) :
    ∃ R S X, valid4 (build4 H {{4,5}} {0} B C D) R S X := by
  have eq : high4.powersetCard 1 = ({{0},{1},{2},{3}} : Graph4) := by decide
  rw [eq] at b
  simp only [mem_insert,mem_singleton] at b
  rcases b with rfl|rfl|rfl|rfl
  · exact cover4_1_0 c d h bd
  · exact cover4_1_1 c d h bd
  · exact cover4_1_2 c d h bd
  · exact cover4_1_3 c d h bd
end EFLM34Low
