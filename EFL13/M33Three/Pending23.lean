module
public import EFL13.M33Three.Pending24
public import EFL13.M33Three.Root23.Physical
@[expose] public section
namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13M33Stars
def pending23 := pending24.erase EFLM33Root23.fixed
theorem after_23 (h : ∀ T ∈ pending23, CoreSol (decoded T))
    (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card ∧ L.card ≤ 4) (q : count Q 4 = 3) : Colorable Q := by
  apply after_24 _ Q lin cover size q
  intro T ht
  by_cases eq : T = EFLM33Root23.fixed
  · rw [eq]
    exact geometric_core _ _ (by decide +kernel) EFLM33Root23.physical
  · exact h _ ((List.mem_erase_of_ne eq).2 ht)
theorem pending23_count : pending23.length = 23 ∧ pending23.Nodup := by decide +kernel
end EFL13M33Three
