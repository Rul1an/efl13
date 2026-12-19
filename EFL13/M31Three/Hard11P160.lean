module
public import EFL13.M31Three.Hard11
@[expose] public section
namespace EFLM31Three.Hard11P160
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Hard11
def extras : List (List Nat) := [[2112, 4224], [2112, 4352], [2112, 4608], [2112, 5120], [2112, 6144], [2176, 2304], [2176, 2560], [2176, 3072], [2176, 4160], [2176, 4224], [2176, 4352], [2176, 4608], [2176, 5120], [2176, 6144], [2304, 2560], [2304, 3072], [2304, 4160], [2304, 4224], [2304, 4352], [2304, 4608], [2304, 5120], [2304, 6144], [2560, 3072], [2560, 4160], [2560, 4224], [2560, 4352], [2560, 4608], [2560, 5120], [2560, 6144], [3072, 4160], [3072, 4224], [3072, 4352]]
theorem c0 : Under (rawFamily key11) (rawFamily (key11 ++ [2112, 4224])) := under_iso (es := key11 ++ [2112, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2682142924680138) (q := 317534071243638) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c1 : Under (rawFamily key11) (rawFamily (key11 ++ [2112, 4352])) := under_iso (es := key11 ++ [2112, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2682126818552778) (q := 317534070195078) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c2 : Under (rawFamily key11) (rawFamily (key11 ++ [2112, 4608])) := under_iso (es := key11 ++ [2112, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2681804696005578) (q := 317534053417878) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c3 : Under (rawFamily key11) (rawFamily (key11 ++ [2112, 5120])) := under_iso (es := key11 ++ [2112, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2675619943099338) (q := 317533784982438) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c4 : Under (rawFamily key11) (rawFamily (key11 ++ [2112, 6144])) := under_odd (by decide +kernel)
theorem c5 : Under (rawFamily key11) (rawFamily (key11 ++ [2176, 2304])) := under_odd (by decide +kernel)
theorem c6 : Under (rawFamily key11) (rawFamily (key11 ++ [2176, 2560])) := under_odd (by decide +kernel)
theorem c7 : Under (rawFamily key11) (rawFamily (key11 ++ [2176, 3072])) := under_odd (by decide +kernel)
theorem c8 : Under (rawFamily key11) (rawFamily (key11 ++ [2176, 4160])) := under_iso (es := key11 ++ [2176, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2418260134013898) (q := 317469646734198) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c9 : Under (rawFamily key11) (rawFamily (key11 ++ [2176, 4224])) := under_odd (by decide +kernel)
theorem c10 : Under (rawFamily key11) (rawFamily (key11 ++ [2176, 4352])) := under_iso (es := key11 ++ [2176, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2682125560261578) (q := 317534069146503) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c11 : Under (rawFamily key11) (rawFamily (key11 ++ [2176, 4608])) := under_iso (es := key11 ++ [2176, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2681803437714378) (q := 317534052369303) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c12 : Under (rawFamily key11) (rawFamily (key11 ++ [2176, 5120])) := under_iso (es := key11 ++ [2176, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2675618684808138) (q := 317533783933863) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c13 : Under (rawFamily key11) (rawFamily (key11 ++ [2176, 6144])) := under_odd (by decide +kernel)
theorem c14 : Under (rawFamily key11) (rawFamily (key11 ++ [2304, 2560])) := under_odd (by decide +kernel)
theorem c15 : Under (rawFamily key11) (rawFamily (key11 ++ [2304, 3072])) := under_odd (by decide +kernel)
theorem c16 : Under (rawFamily key11) (rawFamily (key11 ++ [2304, 4160])) := under_iso (es := key11 ++ [2304, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2418244027886538) (q := 317469645685638) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c17 : Under (rawFamily key11) (rawFamily (key11 ++ [2304, 4224])) := under_iso (es := key11 ++ [2304, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2418242769595338) (q := 317469644637063) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c18 : Under (rawFamily key11) (rawFamily (key11 ++ [2304, 4352])) := under_odd (by decide +kernel)
theorem c19 : Under (rawFamily key11) (rawFamily (key11 ++ [2304, 4608])) := under_iso (es := key11 ++ [2304, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2681779278523338) (q := 317534035592088) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c20 : Under (rawFamily key11) (rawFamily (key11 ++ [2304, 5120])) := under_iso (es := key11 ++ [2304, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2675594525617098) (q := 317533767156648) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c21 : Under (rawFamily key11) (rawFamily (key11 ++ [2304, 6144])) := under_odd (by decide +kernel)
theorem c22 : Under (rawFamily key11) (rawFamily (key11 ++ [2560, 3072])) := under_odd (by decide +kernel)
theorem c23 : Under (rawFamily key11) (rawFamily (key11 ++ [2560, 4160])) := under_iso (es := key11 ++ [2560, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2417921905339338) (q := 317469628908438) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c24 : Under (rawFamily key11) (rawFamily (key11 ++ [2560, 4224])) := under_iso (es := key11 ++ [2560, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2417920647048138) (q := 317469627859863) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c25 : Under (rawFamily key11) (rawFamily (key11 ++ [2560, 4352])) := under_iso (es := key11 ++ [2560, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2417896487857098) (q := 317469611082648) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c26 : Under (rawFamily key11) (rawFamily (key11 ++ [2560, 4608])) := under_odd (by decide +kernel)
theorem c27 : Under (rawFamily key11) (rawFamily (key11 ++ [2560, 5120])) := under_iso (es := key11 ++ [2560, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2675143554051018) (q := 317533498721193) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c28 : Under (rawFamily key11) (rawFamily (key11 ++ [2560, 6144])) := under_odd (by decide +kernel)
theorem c29 : Under (rawFamily key11) (rawFamily (key11 ++ [3072, 4160])) := under_iso (es := key11 ++ [3072, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2411737152433098) (q := 317469360472998) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c30 : Under (rawFamily key11) (rawFamily (key11 ++ [3072, 4224])) := under_iso (es := key11 ++ [3072, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2411735894141898) (q := 317469359424423) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c31 : Under (rawFamily key11) (rawFamily (key11 ++ [3072, 4352])) := under_iso (es := key11 ++ [3072, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2411711734950858) (q := 317469342647208) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem covered : ∀ a ∈ extras, Under (rawFamily key11) (rawFamily (key11 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,True.intro⟩
end EFLM31Three.Hard11P160
