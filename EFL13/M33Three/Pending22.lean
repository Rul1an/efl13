module
public import EFL13.M33Three.Pending23
public import EFL13.M33Three.Root25.Physical
@[expose] public section
namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13M33Stars
def pending22 := pending23.erase EFLM33Root25.fixed
theorem after_22 (h : ∀ T ∈ pending22, CoreSol (decoded T))
    (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card ∧ L.card ≤ 4) (q : count Q 4 = 3) : Colorable Q := by
  apply after_23 _ Q lin cover size q
  intro T ht
  by_cases eq : T = EFLM33Root25.fixed
  · rw [eq]
    exact geometric_core _ _ (by decide +kernel) EFLM33Root25.physical
  · exact h _ ((List.mem_erase_of_ne eq).2 ht)
theorem pending22_count : pending22.length = 22 ∧ pending22.Nodup := by decide +kernel
end EFL13M33Three
