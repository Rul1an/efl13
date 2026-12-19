module
public import EFL13.M31Three.Hard11
@[expose] public section
namespace EFLM31Three.Hard11P192
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Hard11
def extras : List (List Nat) := [[3072, 4608], [3072, 5120], [3072, 6144], [4160, 4224], [4160, 4352], [4160, 4608], [4160, 5120], [4160, 6144], [4224, 4352], [4224, 4608], [4224, 5120], [4224, 6144], [4352, 4608], [4352, 5120], [4352, 6144], [4608, 5120], [4608, 6144], [5120, 6144]]
theorem c0 : Under (rawFamily key11) (rawFamily (key11 ++ [3072, 4608])) := under_iso (es := key11 ++ [3072, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2411260763384778) (q := 317469074211753) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c1 : Under (rawFamily key11) (rawFamily (key11 ++ [3072, 5120])) := under_odd (by decide +kernel)
theorem c2 : Under (rawFamily key11) (rawFamily (key11 ++ [3072, 6144])) := under_odd (by decide +kernel)
theorem c3 : Under (rawFamily key11) (rawFamily (key11 ++ [4160, 4224])) := under_odd (by decide +kernel)
theorem c4 : Under (rawFamily key11) (rawFamily (key11 ++ [4160, 4352])) := under_odd (by decide +kernel)
theorem c5 : Under (rawFamily key11) (rawFamily (key11 ++ [4160, 4608])) := under_odd (by decide +kernel)
theorem c6 : Under (rawFamily key11) (rawFamily (key11 ++ [4160, 5120])) := under_odd (by decide +kernel)
theorem c7 : Under (rawFamily key11) (rawFamily (key11 ++ [4160, 6144])) := under_odd (by decide +kernel)
theorem c8 : Under (rawFamily key11) (rawFamily (key11 ++ [4224, 4352])) := under_odd (by decide +kernel)
theorem c9 : Under (rawFamily key11) (rawFamily (key11 ++ [4224, 4608])) := under_odd (by decide +kernel)
theorem c10 : Under (rawFamily key11) (rawFamily (key11 ++ [4224, 5120])) := under_odd (by decide +kernel)
theorem c11 : Under (rawFamily key11) (rawFamily (key11 ++ [4224, 6144])) := under_odd (by decide +kernel)
theorem c12 : Under (rawFamily key11) (rawFamily (key11 ++ [4352, 4608])) := under_odd (by decide +kernel)
theorem c13 : Under (rawFamily key11) (rawFamily (key11 ++ [4352, 5120])) := under_odd (by decide +kernel)
theorem c14 : Under (rawFamily key11) (rawFamily (key11 ++ [4352, 6144])) := under_odd (by decide +kernel)
theorem c15 : Under (rawFamily key11) (rawFamily (key11 ++ [4608, 5120])) := under_odd (by decide +kernel)
theorem c16 : Under (rawFamily key11) (rawFamily (key11 ++ [4608, 6144])) := under_odd (by decide +kernel)
theorem c17 : Under (rawFamily key11) (rawFamily (key11 ++ [5120, 6144])) := under_odd (by decide +kernel)
theorem covered : ∀ a ∈ extras, Under (rawFamily key11) (rawFamily (key11 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,True.intro⟩
end EFLM31Three.Hard11P192
