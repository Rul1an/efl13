module
public import EFL13.M33Three.Pending21
public import EFL13.M33Three.Root22.Physical
@[expose] public section
namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13M33Stars
def pending20 := pending21.erase EFLM33Root22.fixed
theorem after_20 (h : ∀ T ∈ pending20, CoreSol (decoded T))
    (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card ∧ L.card ≤ 4) (q : count Q 4 = 3) : Colorable Q := by
  apply after_21 _ Q lin cover size q
  intro T ht
  by_cases eq : T = EFLM33Root22.fixed
  · rw [eq]
    exact geometric_core _ _ (by decide +kernel) EFLM33Root22.physical
  · exact h _ ((List.mem_erase_of_ne eq).2 ht)
theorem pending20_count : pending20.length = 20 ∧ pending20.Nodup := by decide +kernel
end EFL13M33Three
