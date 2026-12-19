module
public import EFL13.M33Three.Pending22
public import EFL13.M33Three.Root20.Physical
@[expose] public section
namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13M33Stars
def pending21 := pending22.erase EFLM33Root20.fixed
theorem after_21 (h : ∀ T ∈ pending21, CoreSol (decoded T))
    (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card ∧ L.card ≤ 4) (q : count Q 4 = 3) : Colorable Q := by
  apply after_22 _ Q lin cover size q
  intro T ht
  by_cases eq : T = EFLM33Root20.fixed
  · rw [eq]
    exact geometric_core _ _ (by decide +kernel) EFLM33Root20.physical
  · exact h _ ((List.mem_erase_of_ne eq).2 ht)
theorem pending21_count : pending21.length = 21 ∧ pending21.Nodup := by decide +kernel
end EFL13M33Three
