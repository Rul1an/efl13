module
public import EFL13.M31Three.Hard12
@[expose] public section
namespace EFLM31Three.Hard12P160
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Hard12
def extras : List (List Nat) := [[2112, 4224], [2112, 4352], [2112, 4608], [2112, 5120], [2112, 6144], [2176, 2304], [2176, 2560], [2176, 3072], [2176, 4160], [2176, 4224], [2176, 4352], [2176, 4608], [2176, 5120], [2176, 6144], [2304, 2560], [2304, 3072], [2304, 4160], [2304, 4224], [2304, 4352], [2304, 4608], [2304, 5120], [2304, 6144], [2560, 3072], [2560, 4160], [2560, 4224], [2560, 4352], [2560, 4608], [2560, 5120], [2560, 6144], [3072, 4160], [3072, 4224], [3072, 4352]]
theorem c0 : Under (rawFamily key12) (rawFamily (key12 ++ [2112, 4224])) := under_iso (es := key12 ++ [2112, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2682142924680108) (q := 37158606160758) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c1 : Under (rawFamily key12) (rawFamily (key12 ++ [2112, 4352])) := under_iso (es := key12 ++ [2112, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2682126818552748) (q := 37158605112198) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c2 : Under (rawFamily key12) (rawFamily (key12 ++ [2112, 4608])) := under_iso (es := key12 ++ [2112, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2681804696005548) (q := 37158588334998) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c3 : Under (rawFamily key12) (rawFamily (key12 ++ [2112, 5120])) := under_iso (es := key12 ++ [2112, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2675619943099308) (q := 37158319899558) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c4 : Under (rawFamily key12) (rawFamily (key12 ++ [2112, 6144])) := under_odd (by decide +kernel)
theorem c5 : Under (rawFamily key12) (rawFamily (key12 ++ [2176, 2304])) := under_odd (by decide +kernel)
theorem c6 : Under (rawFamily key12) (rawFamily (key12 ++ [2176, 2560])) := under_odd (by decide +kernel)
theorem c7 : Under (rawFamily key12) (rawFamily (key12 ++ [2176, 3072])) := under_odd (by decide +kernel)
theorem c8 : Under (rawFamily key12) (rawFamily (key12 ++ [2176, 4160])) := under_iso (es := key12 ++ [2176, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2418260134013868) (q := 37094181651318) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c9 : Under (rawFamily key12) (rawFamily (key12 ++ [2176, 4224])) := under_odd (by decide +kernel)
theorem c10 : Under (rawFamily key12) (rawFamily (key12 ++ [2176, 4352])) := under_iso (es := key12 ++ [2176, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2682125560261548) (q := 37158604063623) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c11 : Under (rawFamily key12) (rawFamily (key12 ++ [2176, 4608])) := under_iso (es := key12 ++ [2176, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2681803437714348) (q := 37158587286423) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c12 : Under (rawFamily key12) (rawFamily (key12 ++ [2176, 5120])) := under_iso (es := key12 ++ [2176, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2675618684808108) (q := 37158318850983) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c13 : Under (rawFamily key12) (rawFamily (key12 ++ [2176, 6144])) := under_odd (by decide +kernel)
theorem c14 : Under (rawFamily key12) (rawFamily (key12 ++ [2304, 2560])) := under_odd (by decide +kernel)
theorem c15 : Under (rawFamily key12) (rawFamily (key12 ++ [2304, 3072])) := under_odd (by decide +kernel)
theorem c16 : Under (rawFamily key12) (rawFamily (key12 ++ [2304, 4160])) := under_iso (es := key12 ++ [2304, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2418244027886508) (q := 37094180602758) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c17 : Under (rawFamily key12) (rawFamily (key12 ++ [2304, 4224])) := under_iso (es := key12 ++ [2304, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2418242769595308) (q := 37094179554183) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c18 : Under (rawFamily key12) (rawFamily (key12 ++ [2304, 4352])) := under_odd (by decide +kernel)
theorem c19 : Under (rawFamily key12) (rawFamily (key12 ++ [2304, 4608])) := under_iso (es := key12 ++ [2304, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2681779278523308) (q := 37158570509208) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c20 : Under (rawFamily key12) (rawFamily (key12 ++ [2304, 5120])) := under_iso (es := key12 ++ [2304, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2675594525617068) (q := 37158302073768) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c21 : Under (rawFamily key12) (rawFamily (key12 ++ [2304, 6144])) := under_odd (by decide +kernel)
theorem c22 : Under (rawFamily key12) (rawFamily (key12 ++ [2560, 3072])) := under_odd (by decide +kernel)
theorem c23 : Under (rawFamily key12) (rawFamily (key12 ++ [2560, 4160])) := under_iso (es := key12 ++ [2560, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2417921905339308) (q := 37094163825558) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c24 : Under (rawFamily key12) (rawFamily (key12 ++ [2560, 4224])) := under_iso (es := key12 ++ [2560, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2417920647048108) (q := 37094162776983) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c25 : Under (rawFamily key12) (rawFamily (key12 ++ [2560, 4352])) := under_iso (es := key12 ++ [2560, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2417896487857068) (q := 37094145999768) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c26 : Under (rawFamily key12) (rawFamily (key12 ++ [2560, 4608])) := under_odd (by decide +kernel)
theorem c27 : Under (rawFamily key12) (rawFamily (key12 ++ [2560, 5120])) := under_iso (es := key12 ++ [2560, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2675143554050988) (q := 37158033638313) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c28 : Under (rawFamily key12) (rawFamily (key12 ++ [2560, 6144])) := under_odd (by decide +kernel)
theorem c29 : Under (rawFamily key12) (rawFamily (key12 ++ [3072, 4160])) := under_iso (es := key12 ++ [3072, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2411737152433068) (q := 37093895390118) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c30 : Under (rawFamily key12) (rawFamily (key12 ++ [3072, 4224])) := under_iso (es := key12 ++ [3072, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2411735894141868) (q := 37093894341543) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c31 : Under (rawFamily key12) (rawFamily (key12 ++ [3072, 4352])) := under_iso (es := key12 ++ [3072, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2411711734950828) (q := 37093877564328) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem covered : ∀ a ∈ extras, Under (rawFamily key12) (rawFamily (key12 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,True.intro⟩
end EFLM31Three.Hard12P160
