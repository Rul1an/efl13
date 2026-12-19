module
public import EFL13.TwelvePairs.Hard11
@[expose] public section
namespace EFLTwelvePairs.Hard11P192
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
variable {k : Nat} [Regime k]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLTwelvePairs.Hard11
def extras : List (List Nat) := [[3072, 4608], [3072, 5120], [3072, 6144], [4160, 4224], [4160, 4352], [4160, 4608], [4160, 5120], [4160, 6144], [4224, 4352], [4224, 4608], [4224, 5120], [4224, 6144], [4352, 4608], [4352, 5120], [4352, 6144], [4608, 5120], [4608, 6144], [5120, 6144]]
theorem c0 : Under k (rawFamily key11) (rawFamily (key11 ++ [3072, 4608])) := under_iso (es := key11 ++ [3072, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2411260763384778) (q := 317469074211753) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c1 : Under k (rawFamily key11) (rawFamily (key11 ++ [3072, 5120])) := under_odd (by decide +kernel)
theorem c2 : Under k (rawFamily key11) (rawFamily (key11 ++ [3072, 6144])) := under_odd (by decide +kernel)
theorem c3 : Under k (rawFamily key11) (rawFamily (key11 ++ [4160, 4224])) := under_odd (by decide +kernel)
theorem c4 : Under k (rawFamily key11) (rawFamily (key11 ++ [4160, 4352])) := under_odd (by decide +kernel)
theorem c5 : Under k (rawFamily key11) (rawFamily (key11 ++ [4160, 4608])) := under_odd (by decide +kernel)
theorem c6 : Under k (rawFamily key11) (rawFamily (key11 ++ [4160, 5120])) := under_odd (by decide +kernel)
theorem c7 : Under k (rawFamily key11) (rawFamily (key11 ++ [4160, 6144])) := under_odd (by decide +kernel)
theorem c8 : Under k (rawFamily key11) (rawFamily (key11 ++ [4224, 4352])) := under_odd (by decide +kernel)
theorem c9 : Under k (rawFamily key11) (rawFamily (key11 ++ [4224, 4608])) := under_odd (by decide +kernel)
theorem c10 : Under k (rawFamily key11) (rawFamily (key11 ++ [4224, 5120])) := under_odd (by decide +kernel)
theorem c11 : Under k (rawFamily key11) (rawFamily (key11 ++ [4224, 6144])) := under_odd (by decide +kernel)
theorem c12 : Under k (rawFamily key11) (rawFamily (key11 ++ [4352, 4608])) := under_odd (by decide +kernel)
theorem c13 : Under k (rawFamily key11) (rawFamily (key11 ++ [4352, 5120])) := under_odd (by decide +kernel)
theorem c14 : Under k (rawFamily key11) (rawFamily (key11 ++ [4352, 6144])) := under_odd (by decide +kernel)
theorem c15 : Under k (rawFamily key11) (rawFamily (key11 ++ [4608, 5120])) := under_odd (by decide +kernel)
theorem c16 : Under k (rawFamily key11) (rawFamily (key11 ++ [4608, 6144])) := under_odd (by decide +kernel)
theorem c17 : Under k (rawFamily key11) (rawFamily (key11 ++ [5120, 6144])) := under_odd (by decide +kernel)
theorem covered : ∀ a ∈ extras, Under k (rawFamily key11) (rawFamily (key11 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,True.intro⟩
end EFLTwelvePairs.Hard11P192
