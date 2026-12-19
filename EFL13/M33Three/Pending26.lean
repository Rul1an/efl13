module
public import EFL13.M33Three.Pending27
public import EFL13.M33Three.Root31.Physical
@[expose] public section
namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13M33Stars
def pending26 := pending27.erase EFLM33Root31.fixed
theorem after_26 (h : ∀ T ∈ pending26, CoreSol (decoded T))
    (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card ∧ L.card ≤ 4) (q : count Q 4 = 3) : Colorable Q := by
  apply after_two_roots _ Q lin cover size q
  intro T ht
  by_cases eq : T = EFLM33Root31.fixed
  · rw [eq]
    exact geometric_core _ _ (by decide +kernel) EFLM33Root31.physical
  · exact h _ ((List.mem_erase_of_ne eq).2 ht)
theorem pending26_count : pending26.length = 26 ∧ pending26.Nodup := by decide +kernel
end EFL13M33Three
