module
public import EFL13.TwelvePairs.Hard23
@[expose] public section
namespace EFLTwelvePairs.Hard23P000
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
variable {k : Nat} [Regime k]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLTwelvePairs.Hard23
def extras : List (List Nat) := [[384], [640], [768], [1152], [1280], [1536], [2176], [2304], [2560], [3072], [4224], [4352], [4608], [5120], [6144]]
theorem c0 : Under k (rawFamily key23) (rawFamily (key23 ++ [384])) := under_iso (es := key23 ++ [384]) (dst := EFLM31Three.Case2829.es) (p := 2381924508244908) (q := 36888309552183) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c1 : Under k (rawFamily key23) (rawFamily (key23 ++ [640])) := under_iso (es := key23 ++ [640]) (dst := EFLM31Three.Case2829.es) (p := 2382182206282668) (q := 36957027980343) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c2 : Under k (rawFamily key23) (rawFamily (key23 ++ [768])) := under_iso (es := key23 ++ [768]) (dst := EFLM31Three.Case2829.es) (p := 2382162073623468) (q := 36957026931768) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c3 : Under k (rawFamily key23) (rawFamily (key23 ++ [1152])) := under_iso (es := key23 ++ [1152]) (dst := EFLM31Three.Case2829.es) (p := 2385274582735788) (q := 37025730679863) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c4 : Under k (rawFamily key23) (rawFamily (key23 ++ [1280])) := under_iso (es := key23 ++ [1280]) (dst := EFLM31Three.Case2829.es) (p := 2385254450076588) (q := 37025729631288) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c5 : Under k (rawFamily key23) (rawFamily (key23 ++ [1536])) := under_iso (es := key23 ++ [1536]) (dst := EFLM31Three.Case2829.es) (p := 2384867903019948) (q := 37025712854073) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c6 : Under k (rawFamily key23) (rawFamily (key23 ++ [2176])) := under_iso (es := key23 ++ [2176]) (dst := EFLM31Three.Case2829.es) (p := 2418259931569068) (q := 37094181721143) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c7 : Under k (rawFamily key23) (rawFamily (key23 ++ [2304])) := under_iso (es := key23 ++ [2304]) (dst := EFLM31Three.Case2829.es) (p := 2418239798909868) (q := 37094180672568) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c8 : Under k (rawFamily key23) (rawFamily (key23 ++ [2560])) := under_iso (es := key23 ++ [2560]) (dst := EFLM31Three.Case2829.es) (p := 2417853251853228) (q := 37094163895353) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c9 : Under k (rawFamily key23) (rawFamily (key23 ++ [3072])) := under_iso (es := key23 ++ [3072]) (dst := EFLM31Three.Case2829.es) (p := 2410637706795948) (q := 37093895459898) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c10 : Under k (rawFamily key23) (rawFamily (key23 ++ [4224])) := under_iso (es := key23 ++ [4224]) (dst := EFLM31Three.Case2829.es) (p := 2682142722235308) (q := 37158606230583) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c11 : Under k (rawFamily key23) (rawFamily (key23 ++ [4352])) := under_iso (es := key23 ++ [4352]) (dst := EFLM31Three.Case2829.es) (p := 2682122589576108) (q := 37158605182008) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c12 : Under k (rawFamily key23) (rawFamily (key23 ++ [4608])) := under_iso (es := key23 ++ [4608]) (dst := EFLM31Three.Case2829.es) (p := 2681736042519468) (q := 37158588404793) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c13 : Under k (rawFamily key23) (rawFamily (key23 ++ [5120])) := under_iso (es := key23 ++ [5120]) (dst := EFLM31Three.Case2829.es) (p := 2674520497462188) (q := 37158319969338) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem c14 : Under k (rawFamily key23) (rawFamily (key23 ++ [6144])) := under_iso (es := key23 ++ [6144]) (dst := EFLM31Three.Case2829.es) (p := 2542579102129068) (q := 37154025002043) (by decide +kernel) (by decide +kernel) (by decide +kernel) (Regime.first (k := k))
theorem covered : ∀ a ∈ extras, Under k (rawFamily key23) (rawFamily (key23 ++ a)) := by
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,True.intro⟩
end EFLTwelvePairs.Hard23P000
