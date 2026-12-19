module
public import EFL13.M31Three.Hard11
@[expose] public section
namespace EFLM31Three.Hard11P000
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Hard11
def extras : List (List Nat) := [[192, 320], [192, 384], [192, 576], [192, 640], [192, 768], [192, 1088], [192, 1152], [192, 1280], [192, 1536], [192, 2112], [192, 2176], [192, 2304], [192, 2560], [192, 3072], [192, 4160], [192, 4224], [192, 4352], [192, 4608], [192, 5120], [192, 6144], [320, 384], [320, 576], [320, 640], [320, 768], [320, 1088], [320, 1152], [320, 1280], [320, 1536], [320, 2112], [320, 2176], [320, 2304], [320, 2560]]
theorem c0 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 320])) := under_odd (by decide +kernel)
theorem c1 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 384])) := under_odd (by decide +kernel)
theorem c2 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 576])) := under_odd (by decide +kernel)
theorem c3 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 640])) := under_odd (by decide +kernel)
theorem c4 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 768])) := under_iso (es := key11 ++ [192, 768]) (dst := EFLM31Three.Case15585.es) (p := 2082000433523658) (q := 317311305466758) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c5 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 1088])) := under_odd (by decide +kernel)
theorem c6 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 1152])) := under_odd (by decide +kernel)
theorem c7 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 1280])) := under_iso (es := key11 ++ [192, 1280]) (dst := EFLM31Three.Case15585.es) (p := 2086123602127818) (q := 317380023894918) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c8 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 1536])) := under_iso (es := key11 ++ [192, 1536]) (dst := EFLM31Three.Case15585.es) (p := 2085865904090058) (q := 317380022846358) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c9 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 2112])) := under_odd (by decide +kernel)
theorem c10 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 2176])) := under_odd (by decide +kernel)
theorem c11 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 2304])) := under_iso (es := key11 ++ [192, 2304]) (dst := EFLM31Three.Case15585.es) (p := 2135601625377738) (q := 317448726594438) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c12 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 2560])) := under_iso (es := key11 ++ [192, 2560]) (dst := EFLM31Three.Case15585.es) (p := 2135343927339978) (q := 317448725545878) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c13 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 3072])) := under_iso (es := key11 ++ [192, 3072]) (dst := EFLM31Three.Case15585.es) (p := 2130189966584778) (q := 317448708768678) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c14 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 4160])) := under_odd (by decide +kernel)
theorem c15 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 4224])) := under_odd (by decide +kernel)
theorem c16 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 4352])) := under_iso (es := key11 ++ [192, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2663367206710218) (q := 317517177635718) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c17 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 4608])) := under_iso (es := key11 ++ [192, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2663109508672458) (q := 317517176587158) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c18 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 5120])) := under_iso (es := key11 ++ [192, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2657955547917258) (q := 317517159809958) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c19 : Under (rawFamily key11) (rawFamily (key11 ++ [192, 6144])) := under_iso (es := key11 ++ [192, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2558999501417418) (q := 317516891374518) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c20 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 384])) := under_odd (by decide +kernel)
theorem c21 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 576])) := under_odd (by decide +kernel)
theorem c22 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 640])) := under_iso (es := key11 ++ [320, 640]) (dst := EFLM31Three.Case15585.es) (p := 2082028619246538) (q := 317315600434038) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c23 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 768])) := under_odd (by decide +kernel)
theorem c24 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 1088])) := under_odd (by decide +kernel)
theorem c25 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 1152])) := under_iso (es := key11 ++ [320, 1152]) (dst := EFLM31Three.Case15585.es) (p := 2086151787850698) (q := 317384318862198) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c26 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 1280])) := under_odd (by decide +kernel)
theorem c27 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 1536])) := under_iso (es := key11 ++ [320, 1536]) (dst := EFLM31Three.Case15585.es) (p := 2085877983685578) (q := 317384316765078) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c28 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 2112])) := under_odd (by decide +kernel)
theorem c29 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 2176])) := under_iso (es := key11 ++ [320, 2176]) (dst := EFLM31Three.Case15585.es) (p := 2135629811100618) (q := 317453021561718) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem c30 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 2304])) := under_odd (by decide +kernel)
theorem c31 : Under (rawFamily key11) (rawFamily (key11 ++ [320, 2560])) := under_iso (es := key11 ++ [320, 2560]) (dst := EFLM31Three.Case15585.es) (p := 2135356006935498) (q := 317453019464598) (by decide +kernel) (by decide +kernel) (by decide +kernel) EFLM31Three.Case15585Result.complete
theorem covered : ∀ a ∈ extras, Under (rawFamily key11) (rawFamily (key11 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,True.intro⟩
end EFLM31Three.Hard11P000
