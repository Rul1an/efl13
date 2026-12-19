module
public import EFL13.TwelvePairs.Hard11
@[expose] public section
namespace EFLTwelvePairs.Hard11P096
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
variable {k : Nat} [Regime k]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLTwelvePairs.Hard11
def extras : List (List Nat) := [[768, 2304], [768, 2560], [768, 3072], [768, 4160], [768, 4224], [768, 4352], [768, 4608], [768, 5120], [768, 6144], [1088, 1152], [1088, 1280], [1088, 1536], [1088, 2112], [1088, 2176], [1088, 2304], [1088, 2560], [1088, 3072], [1088, 4160], [1088, 4224], [1088, 4352], [1088, 4608], [1088, 5120], [1088, 6144], [1152, 1280], [1152, 1536], [1152, 2112], [1152, 2176], [1152, 2304], [1152, 2560], [1152, 3072], [1152, 4160], [1152, 4224]]
theorem c0 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 2304])) := under_odd (by decide +kernel)
theorem c1 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 2560])) := under_odd (by decide +kernel)
theorem c2 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 3072])) := under_iso (es := key11 ++ [768, 3072]) (dst := EFLM31Three.Case15585.es) (p := 2130305477716938) (q := 317457263051688) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c3 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 4160])) := under_iso (es := key11 ++ [768, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2382166302600138) (q := 317332491944838) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c4 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 4224])) := under_iso (es := key11 ++ [768, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2382165044308938) (q := 317332490896263) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c5 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 4352])) := under_odd (by decide +kernel)
theorem c6 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 4608])) := under_odd (by decide +kernel)
theorem c7 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 5120])) := under_iso (es := key11 ++ [768, 5120]) (dst := EFLM31Three.Case15585.es) (p := 2658071059049418) (q := 317525714092968) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c8 : Under k (rawFamily key11) (rawFamily (key11 ++ [768, 6144])) := under_iso (es := key11 ++ [768, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2559115012549578) (q := 317525445657528) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c9 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 1152])) := under_odd (by decide +kernel)
theorem c10 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 1280])) := under_odd (by decide +kernel)
theorem c11 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 1536])) := under_odd (by decide +kernel)
theorem c12 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 2112])) := under_odd (by decide +kernel)
theorem c13 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 2176])) := under_iso (es := key11 ++ [1088, 2176]) (dst := EFLM31Three.Case15585.es) (p := 2137884668931018) (q := 317461593670518) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c14 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 2304])) := under_iso (es := key11 ++ [1088, 2304]) (dst := EFLM31Three.Case15585.es) (p := 2137868562803658) (q := 317461592621958) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c15 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 2560])) := under_iso (es := key11 ++ [1088, 2560]) (dst := EFLM31Three.Case15585.es) (p := 2137546440256458) (q := 317461575844758) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c16 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 3072])) := under_odd (by decide +kernel)
theorem c17 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 4160])) := under_odd (by decide +kernel)
theorem c18 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 4224])) := under_iso (es := key11 ++ [1088, 4224]) (dst := EFLM31Three.Case15585.es) (p := 2665650250263498) (q := 317530044711798) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c19 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 4352])) := under_iso (es := key11 ++ [1088, 4352]) (dst := EFLM31Three.Case15585.es) (p := 2665634144136138) (q := 317530043663238) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c20 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 4608])) := under_iso (es := key11 ++ [1088, 4608]) (dst := EFLM31Three.Case15585.es) (p := 2665312021588938) (q := 317530026886038) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c21 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 5120])) := under_odd (by decide +kernel)
theorem c22 : Under k (rawFamily key11) (rawFamily (key11 ++ [1088, 6144])) := under_iso (es := key11 ++ [1088, 6144]) (dst := EFLM31Three.Case15585.es) (p := 2560171222182858) (q := 317529490015158) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c23 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 1280])) := under_odd (by decide +kernel)
theorem c24 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 1536])) := under_odd (by decide +kernel)
theorem c25 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 2112])) := under_iso (es := key11 ++ [1152, 2112]) (dst := EFLM31Three.Case15585.es) (p := 2121391994514378) (q := 317397169161078) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c26 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 2176])) := under_odd (by decide +kernel)
theorem c27 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 2304])) := under_iso (es := key11 ++ [1152, 2304]) (dst := EFLM31Three.Case15585.es) (p := 2137867304512458) (q := 317461591573383) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c28 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 2560])) := under_iso (es := key11 ++ [1152, 2560]) (dst := EFLM31Three.Case15585.es) (p := 2137545181965258) (q := 317461574796183) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c29 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 3072])) := under_odd (by decide +kernel)
theorem c30 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 4160])) := under_iso (es := key11 ++ [1152, 4160]) (dst := EFLM31Three.Case15585.es) (p := 2385274785180618) (q := 317401195692918) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.second (k := k))
theorem c31 : Under k (rawFamily key11) (rawFamily (key11 ++ [1152, 4224])) := under_odd (by decide +kernel)
theorem covered : ∀ a ∈ extras, Under k (rawFamily key11) (rawFamily (key11 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30,c31,True.intro⟩
end EFLTwelvePairs.Hard11P096
