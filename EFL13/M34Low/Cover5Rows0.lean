module
public import EFL13.M34Low.Cover5Shard0
public import EFL13.M34Low.Cover5Shard1
public import EFL13.M34Low.Cover5Shard2
public import EFL13.M34Low.Cover5Shard3
public import EFL13.M34Low.Cover5Shard4
public import EFL13.M34Low.Cover5Shard5
public import EFL13.M34Low.Cover5Shard6
public import EFL13.M34Low.Cover5Shard7
public import EFL13.M34Low.Cover5Shard8
public import EFL13.M34Low.Cover5Shard9
@[expose] public section

namespace EFLM34Low
open Finset

theorem cover5_0 {A B : Finset (Fin 7)} {H : Graph5}
    (a : A ∈ high5.powersetCard 2) (b : B ∈ high5.powersetCard 2)
    (h : H ∈ (high5.powersetCard 2).powersetCard 8)
    (d : degrees5 (build5 H A B false)) :
    ∃ R S X, valid5 (build5 H A B false) R S X := by
  have ha : high5.powersetCard 2 =
    ({{0,1},{0,2},{0,3},{0,4},{1,2},{1,3},{1,4},{2,3},{2,4},{3,4}} : Graph5) := by decide +kernel
  rw [ha] at a
  simp only [mem_insert,mem_singleton] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cover5_shard0 b h d
  · exact cover5_shard1 b h d
  · exact cover5_shard2 b h d
  · exact cover5_shard3 b h d
  · exact cover5_shard4 b h d
  · exact cover5_shard5 b h d
  · exact cover5_shard6 b h d
  · exact cover5_shard7 b h d
  · exact cover5_shard8 b h d
  · exact cover5_shard9 b h d

end EFLM34Low
