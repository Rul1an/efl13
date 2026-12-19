module
public import EFL13.M31Three.Hard12
@[expose] public section
namespace EFLM31Three.Hard12P096
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Hard12
def extras : List (List Nat) := [[768, 2304], [768, 2560], [768, 3072], [768, 4160], [768, 4224], [768, 4352], [768, 4608], [768, 5120], [768, 6144], [1088, 1152], [1088, 1280], [1088, 1536], [1088, 2112], [1088, 2176], [1088, 2304], [1088, 2560], [1088, 3072], [1088, 4160], [1088, 4224], [1088, 4352], [1088, 4608], [1088, 5120], [1088, 6144], [1152, 1280], [1152, 1536], [1152, 2112], [1152, 2176], [1152, 2304], [1152, 2560], [1152, 3072], [1152, 4160], [1152, 4224]]
theorem c0 : Under (rawFamily key12) (rawFamily (key12 ++ [768, 2304])) := under_odd (by decide +kernel)
theorem c1 : Under (rawFamily key12) (rawFamily (key12 ++ [768, 2560])) := under_odd (by decide +kernel)
theorem c2 : Under (rawFamily key12) (rawFamily (key12 ++ [768, 3072])) := under_iso (es := key12 ++ [768, 3072]) (dst := EFLM31Three.Case15585.es) (p := 2130305477716908) (q := 37081797968808) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c3 : Under (rawFamily key12) (rawFamily (key12 ++ [768, 4160])) := under_iso (es := key12 ++ [768, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2382166302600108) (q := 36957026861958) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c4 : Under (rawFamily key12) (rawFamily (key12 ++ [768, 4224])) := under_iso (es := key12 ++ [768, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2382165044308908) (q := 36957025813383) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c5 : Under (rawFamily key12) (rawFamily (key12 ++ [768, 4352])) := under_odd (by decide +kernel)
theorem c6 : Under (rawFamily key12) (rawFamily (key12 ++ [768, 4608])) := under_odd (by decide +kernel)
theorem c7 : Under (rawFamily key12) (rawFamily (key12 ++ [768, 5120])) := under_iso (es := key12 ++ [768, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2658071059049388) (q := 37150249010088) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c8 : Under (rawFamily key12) (rawFamily (key12 ++ [768, 6144])) := under_iso (es := key12 ++ [768, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2559115012549548) (q := 37149980574648) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c9 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 1152])) := under_odd (by decide +kernel)
theorem c10 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 1280])) := under_odd (by decide +kernel)
theorem c11 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 1536])) := under_odd (by decide +kernel)
theorem c12 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 2112])) := under_odd (by decide +kernel)
theorem c13 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 2176])) := under_iso (es := key12 ++ [1088, 2176]) (dst := EFLM31Three.Case15585.es) (p := 2137884668930988) (q := 37086128587638) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c14 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 2304])) := under_iso (es := key12 ++ [1088, 2304]) (dst := EFLM31Three.Case15585.es) (p := 2137868562803628) (q := 37086127539078) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c15 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 2560])) := under_iso (es := key12 ++ [1088, 2560]) (dst := EFLM31Three.Case15585.es) (p := 2137546440256428) (q := 37086110761878) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c16 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 3072])) := under_odd (by decide +kernel)
theorem c17 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 4160])) := under_odd (by decide +kernel)
theorem c18 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 4224])) := under_iso (es := key12 ++ [1088, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2665650250263468) (q := 37154579628918) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c19 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 4352])) := under_iso (es := key12 ++ [1088, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2665634144136108) (q := 37154578580358) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c20 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 4608])) := under_iso (es := key12 ++ [1088, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2665312021588908) (q := 37154561803158) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c21 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 5120])) := under_odd (by decide +kernel)
theorem c22 : Under (rawFamily key12) (rawFamily (key12 ++ [1088, 6144])) := under_iso (es := key12 ++ [1088, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2560171222182828) (q := 37154024932278) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c23 : Under (rawFamily key12) (rawFamily (key12 ++ [1152, 1280])) := under_odd (by decide +kernel)
theorem c24 : Under (rawFamily key12) (rawFamily (key12 ++ [1152, 1536])) := under_odd (by decide +kernel)
theorem c25 : Under (rawFamily key12) (rawFamily (key12 ++ [1152, 2112])) := under_iso (es := key12 ++ [1152, 2112]) (dst := EFLM31Three.Case15585.es) (p := 2121391994514348) (q := 37021704078198) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c26 : Under (rawFamily key12) (rawFamily (key12 ++ [1152, 2176])) := under_odd (by decide +kernel)
theorem c27 : Under (rawFamily key12) (rawFamily (key12 ++ [1152, 2304])) := under_iso (es := key12 ++ [1152, 2304]) (dst := EFLM31Three.Case15585.es) (p := 2137867304512428) (q := 37086126490503) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c28 : Under (rawFamily key12) (rawFamily (key12 ++ [1152, 2560])) := under_iso (es := key12 ++ [1152, 2560]) (dst := EFLM31Three.Case15585.es) (p := 2137545181965228) (q := 37086109713303) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c29 : Under (rawFamily key12) (rawFamily (key12 ++ [1152, 3072])) := under_odd (by decide +kernel)
theorem c30 : Under (rawFamily key12) (rawFamily (key12 ++ [1152, 4160])) := under_iso (es := key12 ++ [1152, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2385274785180588) (q := 37025730610038) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c31 : Under (rawFamily key12) (rawFamily (key12 ++ [1152, 4224])) := under_odd (by decide +kernel)
theorem covered : ∀ a ∈ extras, Under (rawFamily key12) (rawFamily (key12 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,True.intro⟩
end EFLM31Three.Hard12P096
