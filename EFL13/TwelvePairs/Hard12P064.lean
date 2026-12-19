module
public import EFL13.TwelvePairs.Hard12
@[expose] public section
namespace EFLTwelvePairs.Hard12P064
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
variable {k : Nat} [Regime k]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLTwelvePairs.Hard12
def extras : List (List Nat) := [[576, 2176], [576, 2304], [576, 2560], [576, 3072], [576, 4160], [576, 4224], [576, 4352], [576, 4608], [576, 5120], [576, 6144], [640, 768], [640, 1088], [640, 1152], [640, 1280], [640, 1536], [640, 2112], [640, 2176], [640, 2304], [640, 2560], [640, 3072], [640, 4160], [640, 4224], [640, 4352], [640, 4608], [640, 5120], [640, 6144], [768, 1088], [768, 1152], [768, 1280], [768, 1536], [768, 2112], [768, 2176]]
theorem c0 : Under k (rawFamily key12) (rawFamily (key12 ++ [576, 2176])) := under_iso (es := key12 ++ [576, 2176]) (dst := EFLM31Three.Case15585.es) (p := 2135823084628908) (q := 37081850397558) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c1 : Under k (rawFamily key12) (rawFamily (key12 ++ [576, 2304])) := under_iso (es := key12 ++ [576, 2304]) (dst := EFLM31Three.Case15585.es) (p := 2135806978501548) (q := 37081849348998) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c2 : Under k (rawFamily key12) (rawFamily (key12 ++ [576, 2560])) := under_odd (by decide +kernel)
theorem c3 : Under k (rawFamily key12) (rawFamily (key12 ++ [576, 3072])) := under_iso (es := key12 ++ [576, 3072]) (dst := EFLM31Three.Case15585.es) (p := 2130330895199148) (q := 37081815794598) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c4 : Under k (rawFamily key12) (rawFamily (key12 ++ [576, 4160])) := under_odd (by decide +kernel)
theorem c5 : Under k (rawFamily key12) (rawFamily (key12 ++ [576, 4224])) := under_iso (es := key12 ++ [576, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2663588665961388) (q := 37150301438838) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c6 : Under k (rawFamily key12) (rawFamily (key12 ++ [576, 4352])) := under_iso (es := key12 ++ [576, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2663572559834028) (q := 37150300390278) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c7 : Under k (rawFamily key12) (rawFamily (key12 ++ [576, 4608])) := under_odd (by decide +kernel)
theorem c8 : Under k (rawFamily key12) (rawFamily (key12 ++ [576, 5120])) := under_iso (es := key12 ++ [576, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2658096476531628) (q := 37150266835878) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c9 : Under k (rawFamily key12) (rawFamily (key12 ++ [576, 6144])) := under_iso (es := key12 ++ [576, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2559140430031788) (q := 37149998400438) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c10 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 768])) := under_odd (by decide +kernel)
theorem c11 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 1088])) := under_iso (es := key12 ++ [640, 1088]) (dst := EFLM31Three.Case15585.es) (p := 2085314269227948) (q := 36948723188598) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c12 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 1152])) := under_odd (by decide +kernel)
theorem c13 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 1280])) := under_iso (es := key12 ++ [640, 1280]) (dst := EFLM31Three.Case15585.es) (p := 2086327696960428) (q := 37013145600903) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c14 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 1536])) := under_odd (by decide +kernel)
theorem c15 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 2112])) := under_iso (es := key12 ++ [640, 2112]) (dst := EFLM31Three.Case15585.es) (p := 2118299618061228) (q := 36953001378678) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c16 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 2176])) := under_odd (by decide +kernel)
theorem c17 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 2304])) := under_iso (es := key12 ++ [640, 2304]) (dst := EFLM31Three.Case15585.es) (p := 2135805720210348) (q := 37081848300423) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c18 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 2560])) := under_odd (by decide +kernel)
theorem c19 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 3072])) := under_iso (es := key12 ++ [640, 3072]) (dst := EFLM31Three.Case15585.es) (p := 2130329636907948) (q := 37081814746023) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c20 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 4160])) := under_iso (es := key12 ++ [640, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2382182408727468) (q := 36957027910518) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c21 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 4224])) := under_odd (by decide +kernel)
theorem c22 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 4352])) := under_iso (es := key12 ++ [640, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2663571301542828) (q := 37150299341703) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c23 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 4608])) := under_odd (by decide +kernel)
theorem c24 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 5120])) := under_iso (es := key12 ++ [640, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2658095218240428) (q := 37150265787303) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c25 : Under k (rawFamily key12) (rawFamily (key12 ++ [640, 6144])) := under_iso (es := key12 ++ [640, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2559139171740588) (q := 37149997351863) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c26 : Under k (rawFamily key12) (rawFamily (key12 ++ [768, 1088])) := under_iso (es := key12 ++ [768, 1088]) (dst := EFLM31Three.Case15585.es) (p := 2085298163100588) (q := 36948722140038) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c27 : Under k (rawFamily key12) (rawFamily (key12 ++ [768, 1152])) := under_iso (es := key12 ++ [768, 1152]) (dst := EFLM31Three.Case15585.es) (p := 2085296904809388) (q := 36948721091463) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c28 : Under k (rawFamily key12) (rawFamily (key12 ++ [768, 1280])) := under_odd (by decide +kernel)
theorem c29 : Under k (rawFamily key12) (rawFamily (key12 ++ [768, 1536])) := under_odd (by decide +kernel)
theorem c30 : Under k (rawFamily key12) (rawFamily (key12 ++ [768, 2112])) := under_iso (es := key12 ++ [768, 2112]) (dst := EFLM31Three.Case15585.es) (p := 2118283511933868) (q := 36953000330118) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c31 : Under k (rawFamily key12) (rawFamily (key12 ++ [768, 2176])) := under_iso (es := key12 ++ [768, 2176]) (dst := EFLM31Three.Case15585.es) (p := 2118282253642668) (q := 36952999281543) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem covered : ∀ a ∈ extras, Under k (rawFamily key12) (rawFamily (key12 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,True.intro⟩
end EFLTwelvePairs.Hard12P064
