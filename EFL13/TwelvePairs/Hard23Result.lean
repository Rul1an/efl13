module
public import EFL13.TwelvePairs.Hard23P000
@[expose] public section
namespace EFLTwelvePairs.Hard23Result
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
variable {k : Nat} [Regime k]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLTwelvePairs.Hard23
def chunks : List (List (List Nat)) := [EFLTwelvePairs.Hard23P000.extras]
theorem closed : Excluded k (rawFamily key23) := by
  apply complete_extensions key23 outside invalid 1 (by decide +kernel) (by decide +kernel) touched
  intro E mem
  have eq : (rawFamily outside).powersetCard 1 = (chunks.flatten.map rawFamily).toFinset := by decide +kernel
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (eq ▸ mem))
  obtain ⟨b,mb,ab⟩ := List.mem_flatten.mp ma
  have all : ∀ b ∈ chunks, ∀ a ∈ b, Under k (rawFamily key23) (rawFamily (key23 ++ a)) := by
    apply mem_every
    exact ⟨EFLTwelvePairs.Hard23P000.covered,True.intro⟩
  simpa only [rawFamily,List.map_append,List.toFinset_append] using all b mb a ab
end EFLTwelvePairs.Hard23Result
