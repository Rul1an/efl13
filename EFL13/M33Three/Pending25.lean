module
public import EFL13.M33Three.Pending26
public import EFL13.M33Three.Root26.Physical
@[expose] public section
namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13M33Stars
def pending25 := pending26.erase EFLM33Root26.fixed
theorem after_25 (h : ∀ T ∈ pending25, CoreSol (decoded T))
    (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card ∧ L.card ≤ 4) (q : count Q 4 = 3) : Colorable Q := by
  apply after_26 _ Q lin cover size q
  intro T ht
  by_cases eq : T = EFLM33Root26.fixed
  · rw [eq]
    exact geometric_core _ _ (by decide +kernel) EFLM33Root26.physical
  · exact h _ ((List.mem_erase_of_ne eq).2 ht)
theorem pending25_count : pending25.length = 25 ∧ pending25.Nodup := by decide +kernel
end EFL13M33Three
