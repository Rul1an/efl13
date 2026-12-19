module
public import EFL13.TwelvePairs.Hard11
@[expose] public section
namespace EFLTwelvePairs.Hard11P128
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
variable {k : Nat} [Regime k]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLTwelvePairs.Hard11
def extras : List (List Nat) := [[1152, 4352], [1152, 4608], [1152, 5120], [1152, 6144], [1280, 1536], [1280, 2112], [1280, 2176], [1280, 2304], [1280, 2560], [1280, 3072], [1280, 4160], [1280, 4224], [1280, 4352], [1280, 4608], [1280, 5120], [1280, 6144], [1536, 2112], [1536, 2176], [1536, 2304], [1536, 2560], [1536, 3072], [1536, 4160], [1536, 4224], [1536, 4352], [1536, 4608], [1536, 5120], [1536, 6144], [2112, 2176], [2112, 2304], [2112, 2560], [2112, 3072], [2112, 4160]]
theorem c0 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 4352])) := under_iso (es := key11 ++ [1152, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2665632885844938) (q := 317530042614663) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c1 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 4608])) := under_iso (es := key11 ++ [1152, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2665310763297738) (q := 317530025837463) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c2 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 5120])) := under_odd (by decide +kernel)
theorem c3 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 6144])) := under_iso (es := key11 ++ [1152, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2560169963891658) (q := 317529488966583) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c4 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 1536])) := under_odd (by decide +kernel)
theorem c5 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 2112])) := under_iso (es := key11 ++ [1280, 2112]) (dst := EFLM31Three.Case15585.es) (p := 2121375888387018) (q := 317397168112518) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c6 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 2176])) := under_iso (es := key11 ++ [1280, 2176]) (dst := EFLM31Three.Case15585.es) (p := 2121374630095818) (q := 317397167063943) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c7 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 2304])) := under_odd (by decide +kernel)
theorem c8 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 2560])) := under_iso (es := key11 ++ [1280, 2560]) (dst := EFLM31Three.Case15585.es) (p := 2137521022774218) (q := 317461558018968) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c9 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 3072])) := under_odd (by decide +kernel)
theorem c10 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 4160])) := under_iso (es := key11 ++ [1280, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2385258679053258) (q := 317401194644358) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c11 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 4224])) := under_iso (es := key11 ++ [1280, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2385257420762058) (q := 317401193595783) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c12 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 4352])) := under_odd (by decide +kernel)
theorem c13 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 4608])) := under_iso (es := key11 ++ [1280, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2665286604106698) (q := 317530009060248) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c14 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 5120])) := under_odd (by decide +kernel)
theorem c15 : Under k (rawFamily key11) (rawFamily (key11 ++ [1280, 6144])) := under_iso (es := key11 ++ [1280, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2560145804700618) (q := 317529472189368) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c16 : Under k (rawFamily key11) (rawFamily (key11 ++ [1536, 2112])) := under_iso (es := key11 ++ [1536, 2112]) (dst := EFLM31Three.Case15585.es) (p := 2121053765839818) (q := 317397151335318) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c17 : Under k (rawFamily key11) (rawFamily (key11 ++ [1536, 2176])) := under_iso (es := key11 ++ [1536, 2176]) (dst := EFLM31Three.Case15585.es) (p := 2121052507548618) (q := 317397150286743) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c18 : Under k (rawFamily key11) (rawFamily (key11 ++ [1536, 2304])) := under_iso (es := key11 ++ [1536, 2304]) (dst := EFLM31Three.Case15585.es) (p := 2121028348357578) (q := 317397133509528) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c19 : Under k (rawFamily key11) (rawFamily (key11 ++ [1536, 2560])) := under_odd (by decide +kernel)
theorem c20 : Under k (rawFamily key11) (rawFamily (key11 ++ [1536, 3072])) := under_odd (by decide +kernel)
theorem c21 : Under k (rawFamily key11) (rawFamily (key11 ++ [1536, 4160])) := under_iso (es := key11 ++ [1536, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2384936556506058) (q := 317401177867158) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c22 : Under k (rawFamily key11) (rawFamily (key11 ++ [1536, 4224])) := under_iso (es := key11 ++ [1536, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2384935298214858) (q := 317401176818583) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c23 : Under k (rawFamily key11) (rawFamily (key11 ++ [1536, 4352])) := under_iso (es := key11 ++ [1536, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2384911139023818) (q := 317401160041368) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c24 : Under k (rawFamily key11) (rawFamily (key11 ++ [1536, 4608])) := under_odd (by decide +kernel)
theorem c25 : Under k (rawFamily key11) (rawFamily (key11 ++ [1536, 5120])) := under_odd (by decide +kernel)
theorem c26 : Under k (rawFamily key11) (rawFamily (key11 ++ [1536, 6144])) := under_iso (es := key11 ++ [1536, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2559694833134538) (q := 317529203753913) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c27 : Under k (rawFamily key11) (rawFamily (key11 ++ [2112, 2176])) := under_odd (by decide +kernel)
theorem c28 : Under k (rawFamily key11) (rawFamily (key11 ++ [2112, 2304])) := under_odd (by decide +kernel)
theorem c29 : Under k (rawFamily key11) (rawFamily (key11 ++ [2112, 2560])) := under_odd (by decide +kernel)
theorem c30 : Under k (rawFamily key11) (rawFamily (key11 ++ [2112, 3072])) := under_odd (by decide +kernel)
theorem c31 : Under k (rawFamily key11) (rawFamily (key11 ++ [2112, 4160])) := under_odd (by decide +kernel)
theorem covered : ∀ a ∈ extras, Under k (rawFamily key11) (rawFamily (key11 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,True.intro⟩
end EFLTwelvePairs.Hard11P128
