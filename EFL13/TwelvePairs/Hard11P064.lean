module
public import EFL13.TwelvePairs.Hard11
@[expose] public section
namespace EFLTwelvePairs.Hard11P064
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
variable {k : Nat} [Regime k]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLTwelvePairs.Hard11
def extras : List (List Nat) := [[576, 2176], [576, 2304], [576, 2560], [576, 3072], [576, 4160], [576, 4224], [576, 4352], [576, 4608], [576, 5120], [576, 6144], [640, 768], [640, 1088], [640, 1152], [640, 1280], [640, 1536], [640, 2112], [640, 2176], [640, 2304], [640, 2560], [640, 3072], [640, 4160], [640, 4224], [640, 4352], [640, 4608], [640, 5120], [640, 6144], [768, 1088], [768, 1152], [768, 1280], [768, 1536], [768, 2112], [768, 2176]]
theorem c0 : Under k (rawFamily key11) (rawFamily (key11 ++ [576, 2176])) := under_iso (es := key11 ++ [576, 2176]) (dst := EFLM31Three.Case15585.es) (p := 2135823084628938) (q := 317457315480438) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c1 : Under k (rawFamily key11) (rawFamily (key11 ++ [576, 2304])) := under_iso (es := key11 ++ [576, 2304]) (dst := EFLM31Three.Case15585.es) (p := 2135806978501578) (q := 317457314431878) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c2 : Under k (rawFamily key11) (rawFamily (key11 ++ [576, 2560])) := under_odd (by decide +kernel)
theorem c3 : Under k (rawFamily key11) (rawFamily (key11 ++ [576, 3072])) := under_iso (es := key11 ++ [576, 3072]) (dst := EFLM31Three.Case15585.es) (p := 2130330895199178) (q := 317457280877478) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c4 : Under k (rawFamily key11) (rawFamily (key11 ++ [576, 4160])) := under_odd (by decide +kernel)
theorem c5 : Under k (rawFamily key11) (rawFamily (key11 ++ [576, 4224])) := under_iso (es := key11 ++ [576, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2663588665961418) (q := 317525766521718) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c6 : Under k (rawFamily key11) (rawFamily (key11 ++ [576, 4352])) := under_iso (es := key11 ++ [576, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2663572559834058) (q := 317525765473158) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c7 : Under k (rawFamily key11) (rawFamily (key11 ++ [576, 4608])) := under_odd (by decide +kernel)
theorem c8 : Under k (rawFamily key11) (rawFamily (key11 ++ [576, 5120])) := under_iso (es := key11 ++ [576, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2658096476531658) (q := 317525731918758) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c9 : Under k (rawFamily key11) (rawFamily (key11 ++ [576, 6144])) := under_iso (es := key11 ++ [576, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2559140430031818) (q := 317525463483318) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c10 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 768])) := under_odd (by decide +kernel)
theorem c11 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 1088])) := under_iso (es := key11 ++ [640, 1088]) (dst := EFLM31Three.Case15585.es) (p := 2085314269227978) (q := 317324188271478) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c12 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 1152])) := under_odd (by decide +kernel)
theorem c13 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 1280])) := under_iso (es := key11 ++ [640, 1280]) (dst := EFLM31Three.Case15585.es) (p := 2086327696960458) (q := 317388610683783) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c14 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 1536])) := under_odd (by decide +kernel)
theorem c15 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 2112])) := under_iso (es := key11 ++ [640, 2112]) (dst := EFLM31Three.Case15585.es) (p := 2118299618061258) (q := 317328466461558) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c16 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 2176])) := under_odd (by decide +kernel)
theorem c17 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 2304])) := under_iso (es := key11 ++ [640, 2304]) (dst := EFLM31Three.Case15585.es) (p := 2135805720210378) (q := 317457313383303) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c18 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 2560])) := under_odd (by decide +kernel)
theorem c19 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 3072])) := under_iso (es := key11 ++ [640, 3072]) (dst := EFLM31Three.Case15585.es) (p := 2130329636907978) (q := 317457279828903) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c20 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 4160])) := under_iso (es := key11 ++ [640, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2382182408727498) (q := 317332492993398) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c21 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 4224])) := under_odd (by decide +kernel)
theorem c22 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 4352])) := under_iso (es := key11 ++ [640, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2663571301542858) (q := 317525764424583) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c23 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 4608])) := under_odd (by decide +kernel)
theorem c24 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 5120])) := under_iso (es := key11 ++ [640, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2658095218240458) (q := 317525730870183) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c25 : Under k (rawFamily key11) (rawFamily (key11 ++ [640, 6144])) := under_iso (es := key11 ++ [640, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2559139171740618) (q := 317525462434743) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c26 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 1088])) := under_iso (es := key11 ++ [768, 1088]) (dst := EFLM31Three.Case15585.es) (p := 2085298163100618) (q := 317324187222918) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c27 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 1152])) := under_iso (es := key11 ++ [768, 1152]) (dst := EFLM31Three.Case15585.es) (p := 2085296904809418) (q := 317324186174343) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c28 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 1280])) := under_odd (by decide +kernel)
theorem c29 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 1536])) := under_odd (by decide +kernel)
theorem c30 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 2112])) := under_iso (es := key11 ++ [768, 2112]) (dst := EFLM31Three.Case15585.es) (p := 2118283511933898) (q := 317328465412998) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c31 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 2176])) := under_iso (es := key11 ++ [768, 2176]) (dst := EFLM31Three.Case15585.es) (p := 2118282253642698) (q := 317328464364423) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem covered : ∀ a ∈ extras, Under k (rawFamily key11) (rawFamily (key11 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,True.intro⟩
end EFLTwelvePairs.Hard11P064
