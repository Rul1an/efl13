module
public import EFL13.M34Low.Cover4Shard3_0
public import EFL13.M34Low.Cover4Shard3_1
public import EFL13.M34Low.Cover4Shard3_2
public import EFL13.M34Low.Cover4Shard3_3
@[expose] public section

namespace EFLM34Low
open Finset
theorem cover4_3 {B C D : Finset (Fin 8)} {H : Graph4}
    (b : B ∈ high4.powersetCard 1) (c : C ∈ high4.powersetCard 1)
    (d : D ∈ high4.powersetCard 2)
    (h : H ∈ (high4.powersetCard 2).powersetCard 6)
    (bd : degrees4 (build4 H {{4,5},{4,6}} ∅ B C D)) :
    ∃ R S X, valid4 (build4 H {{4,5},{4,6}} ∅ B C D) R S X := by
  have eq : high4.powersetCard 1 = ({{0},{1},{2},{3}} : Graph4) := by decide
  rw [eq] at b
  simp only [mem_insert,mem_singleton] at b
  rcases b with rfl|rfl|rfl|rfl
  · exact cover4_3_0 c d h bd
  · exact cover4_3_1 c d h bd
  · exact cover4_3_2 c d h bd
  · exact cover4_3_3 c d h bd
end EFLM34Low
