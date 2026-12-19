module
public import EFL13.TwelvePairs.Hard12
@[expose] public section
namespace EFLTwelvePairs.Hard12P000
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
variable {k : Nat} [Regime k]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLTwelvePairs.Hard12
def extras : List (List Nat) := [[192, 320], [192, 384], [192, 576], [192, 640], [192, 768], [192, 1088], [192, 1152], [192, 1280], [192, 1536], [192, 2112], [192, 2176], [192, 2304], [192, 2560], [192, 3072], [192, 4160], [192, 4224], [192, 4352], [192, 4608], [192, 5120], [192, 6144], [320, 384], [320, 576], [320, 640], [320, 768], [320, 1088], [320, 1152], [320, 1280], [320, 1536], [320, 2112], [320, 2176], [320, 2304], [320, 2560]]
theorem c0 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 320])) := under_odd (by decide +kernel)
theorem c1 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 384])) := under_odd (by decide +kernel)
theorem c2 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 576])) := under_odd (by decide +kernel)
theorem c3 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 640])) := under_odd (by decide +kernel)
theorem c4 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 768])) := under_iso (es := key12 ++ [192, 768]) (dst := EFLM31Three.Case15585.es) (p := 2082000433523628) (q := 36935840383878) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c5 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 1088])) := under_odd (by decide +kernel)
theorem c6 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 1152])) := under_odd (by decide +kernel)
theorem c7 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 1280])) := under_iso (es := key12 ++ [192, 1280]) (dst := EFLM31Three.Case15585.es) (p := 2086123602127788) (q := 37004558812038) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c8 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 1536])) := under_iso (es := key12 ++ [192, 1536]) (dst := EFLM31Three.Case15585.es) (p := 2085865904090028) (q := 37004557763478) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c9 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 2112])) := under_odd (by decide +kernel)
theorem c10 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 2176])) := under_odd (by decide +kernel)
theorem c11 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 2304])) := under_iso (es := key12 ++ [192, 2304]) (dst := EFLM31Three.Case15585.es) (p := 2135601625377708) (q := 37073261511558) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c12 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 2560])) := under_iso (es := key12 ++ [192, 2560]) (dst := EFLM31Three.Case15585.es) (p := 2135343927339948) (q := 37073260462998) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c13 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 3072])) := under_iso (es := key12 ++ [192, 3072]) (dst := EFLM31Three.Case15585.es) (p := 2130189966584748) (q := 37073243685798) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c14 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 4160])) := under_odd (by decide +kernel)
theorem c15 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 4224])) := under_odd (by decide +kernel)
theorem c16 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 4352])) := under_iso (es := key12 ++ [192, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2663367206710188) (q := 37141712552838) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c17 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 4608])) := under_iso (es := key12 ++ [192, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2663109508672428) (q := 37141711504278) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c18 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 5120])) := under_iso (es := key12 ++ [192, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2657955547917228) (q := 37141694727078) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c19 : Under k (rawFamily key12) (rawFamily (key12 ++ [192, 6144])) := under_iso (es := key12 ++ [192, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2558999501417388) (q := 37141426291638) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c20 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 384])) := under_odd (by decide +kernel)
theorem c21 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 576])) := under_odd (by decide +kernel)
theorem c22 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 640])) := under_iso (es := key12 ++ [320, 640]) (dst := EFLM31Three.Case15585.es) (p := 2082028619246508) (q := 36940135351158) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c23 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 768])) := under_odd (by decide +kernel)
theorem c24 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 1088])) := under_odd (by decide +kernel)
theorem c25 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 1152])) := under_iso (es := key12 ++ [320, 1152]) (dst := EFLM31Three.Case15585.es) (p := 2086151787850668) (q := 37008853779318) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c26 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 1280])) := under_odd (by decide +kernel)
theorem c27 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 1536])) := under_iso (es := key12 ++ [320, 1536]) (dst := EFLM31Three.Case15585.es) (p := 2085877983685548) (q := 37008851682198) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c28 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 2112])) := under_odd (by decide +kernel)
theorem c29 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 2176])) := under_iso (es := key12 ++ [320, 2176]) (dst := EFLM31Three.Case15585.es) (p := 2135629811100588) (q := 37077556478838) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c30 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 2304])) := under_odd (by decide +kernel)
theorem c31 : Under k (rawFamily key12) (rawFamily (key12 ++ [320, 2560])) := under_iso (es := key12 ++ [320, 2560]) (dst := EFLM31Three.Case15585.es) (p := 2135356006935468) (q := 37077554381718) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem covered : ∀ a ∈ extras, Under k (rawFamily key12) (rawFamily (key12 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,True.intro⟩
end EFLTwelvePairs.Hard12P000
