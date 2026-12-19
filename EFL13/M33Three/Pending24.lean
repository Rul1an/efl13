module
public import EFL13.M33Three.Pending25
public import EFL13.M33Three.Root28.Physical
@[expose] public section
namespace EFL13M33Three
open EFL13Geometry EFL13Completion EFL13M33Stars
def pending24 := pending25.erase EFLM33Root28.fixed
theorem after_24 (h : ∀ T ∈ pending24, CoreSol (decoded T))
    (Q : Family) (lin : Linear Q) (cover : Covers Q)
    (size : ∀ L ∈ Q, 2 ≤ L.card ∧ L.card ≤ 4) (q : count Q 4 = 3) : Colorable Q := by
  apply after_25 _ Q lin cover size q
  intro T ht
  by_cases eq : T = EFLM33Root28.fixed
  · rw [eq]
    exact geometric_core _ _ (by decide +kernel) EFLM33Root28.physical
  · exact h _ ((List.mem_erase_of_ne eq).2 ht)
theorem pending24_count : pending24.length = 24 ∧ pending24.Nodup := by decide +kernel
end EFL13M33Three
