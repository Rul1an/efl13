module
public import EFL13.Wanted
@[expose] public section

namespace EFL4Long

namespace EflAux0386
def small : List ℕ := (List.range 8).map (· + 3)

end EflAux0386
open EflAux0386 (small)
def possibleWidths : List Widths :=
  (small.flatMap fun a =>
    small.flatMap fun b =>
      small.flatMap fun c =>
        small.map fun d => ⟨a,b,c,d⟩).filter
    (fun w => decide (w.a ≤ w.b ∧ w.b ≤ w.c ∧ w.c ≤ w.d ∧ w.total ≤ 19))

theorem widths_mem (w : Widths) (low : 3 ≤ w.a)
    (ab : w.a ≤ w.b) (bc : w.b ≤ w.c) (cd : w.c ≤ w.d) (total : w.total ≤ 19) :
    w ∈ possibleWidths := by
  have sum : w.a + w.b + w.c + w.d ≤ 19 := total
  have small_mem (n : ℕ) (lo : 3 ≤ n) (hi : n ≤ 10) : n ∈ small := by
    refine List.mem_map.mpr ⟨n-3,List.mem_range.mpr (by omega),?_⟩
    omega
  apply List.mem_filter.mpr
  refine ⟨?_,decide_eq_true ⟨ab,bc,cd,total⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨w.a,small_mem w.a low (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨w.b,small_mem w.b (by omega) (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨w.c,small_mem w.c (by omega) (by omega),?_⟩
  exact List.mem_map.mpr ⟨w.d,small_mem w.d (by omega) (by omega),rfl⟩

end EFL4Long
