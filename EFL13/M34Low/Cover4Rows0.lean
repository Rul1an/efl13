module
public import EFL13.M34Low.Cover4Shard0_0
public import EFL13.M34Low.Cover4Shard0_1
public import EFL13.M34Low.Cover4Shard0_2
public import EFL13.M34Low.Cover4Shard0_3
public import EFL13.M34Low.Cover4Shard0_4
public import EFL13.M34Low.Cover4Shard0_5
@[expose] public section

namespace EFLM34Low
open Finset
theorem cover4_0 {B C D : Finset (Fin 8)} {H : Graph4}
    (b : B ∈ high4.powersetCard 2) (c : C ∈ high4.powersetCard 2)
    (d : D ∈ high4.powersetCard 2)
    (h : H ∈ (high4.powersetCard 2).powersetCard 4)
    (bd : degrees4 (build4 H ∅ {0,1} B C D)) :
    ∃ R S X, valid4 (build4 H ∅ {0,1} B C D) R S X := by
  have eq : high4.powersetCard 2 = ({{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} : Graph4) := by decide
  rw [eq] at b
  simp only [mem_insert,mem_singleton] at b
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover4_0_0 c d h bd
  · exact cover4_0_1 c d h bd
  · exact cover4_0_2 c d h bd
  · exact cover4_0_3 c d h bd
  · exact cover4_0_4 c d h bd
  · exact cover4_0_5 c d h bd
end EFLM34Low
