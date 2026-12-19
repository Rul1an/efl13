module
public import EFL13.TwelvePairs.Hard12P000
public import EFL13.TwelvePairs.Hard12P032
public import EFL13.TwelvePairs.Hard12P064
public import EFL13.TwelvePairs.Hard12P096
public import EFL13.TwelvePairs.Hard12P128
public import EFL13.TwelvePairs.Hard12P160
public import EFL13.TwelvePairs.Hard12P192
@[expose] public section
namespace EFLTwelvePairs.Hard12Result
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
variable {k : Nat} [Regime k]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLTwelvePairs.Hard12
def chunks : List (List (List Nat)) := [EFLTwelvePairs.Hard12P000.extras,EFLTwelvePairs.Hard12P032.extras,EFLTwelvePairs.Hard12P064.extras,EFLTwelvePairs.Hard12P096.extras,EFLTwelvePairs.Hard12P128.extras,EFLTwelvePairs.Hard12P160.extras,EFLTwelvePairs.Hard12P192.extras]
theorem closed : Excluded k (rawFamily key12) := by
  apply complete_extensions key12 outside invalid 2 (by decide +kernel) (by decide +kernel) touched
  intro E mem
  have eq : (rawFamily outside).powersetCard 2 = (chunks.flatten.map rawFamily).toFinset := by decide +kernel
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (eq ▸ mem))
  obtain ⟨b,mb,ab⟩ := List.mem_flatten.mp ma
  have all : ∀ b ∈ chunks, ∀ a ∈ b, Under k (rawFamily key12) (rawFamily (key12 ++ a)) := by
    apply mem_every
    exact ⟨EFLTwelvePairs.Hard12P000.covered,EFLTwelvePairs.Hard12P032.covered,EFLTwelvePairs.Hard12P064.covered,EFLTwelvePairs.Hard12P096.covered,EFLTwelvePairs.Hard12P128.covered,EFLTwelvePairs.Hard12P160.covered,EFLTwelvePairs.Hard12P192.covered,True.intro⟩
  simpa only [rawFamily,List.map_append,List.toFinset_append] using all b mb a ab
end EFLTwelvePairs.Hard12Result
