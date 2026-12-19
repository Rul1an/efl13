module
public import EFL13.M31Three.Hard11P000
public import EFL13.M31Three.Hard11P032
public import EFL13.M31Three.Hard11P064
public import EFL13.M31Three.Hard11P096
public import EFL13.M31Three.Hard11P128
public import EFL13.M31Three.Hard11P160
public import EFL13.M31Three.Hard11P192
@[expose] public section
namespace EFLM31Three.Hard11Result
open Finset EFL13Geometry EFLRestColours EFLM36Census EFLM31Three.Models EFLM36Star EFLMask
attribute [local instance 2500] Finset.decidableDforallFinset
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Hard11
def chunks : List (List (List Nat)) := [EFLM31Three.Hard11P000.extras,EFLM31Three.Hard11P032.extras,EFLM31Three.Hard11P064.extras,EFLM31Three.Hard11P096.extras,EFLM31Three.Hard11P128.extras,EFLM31Three.Hard11P160.extras,EFLM31Three.Hard11P192.extras]
theorem closed : Excluded (rawFamily key11) := by
  apply complete_extensions key11 outside invalid 2 (by decide +kernel) (by decide +kernel) touched
  intro E mem
  have eq : (rawFamily outside).powersetCard 2 = (chunks.flatten.map rawFamily).toFinset := by decide +kernel
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (eq ▸ mem))
  obtain ⟨b,mb,ab⟩ := List.mem_flatten.mp ma
  have all : ∀ b ∈ chunks, ∀ a ∈ b, Under (rawFamily key11) (rawFamily (key11 ++ a)) := by
    apply mem_every
    exact ⟨EFLM31Three.Hard11P000.covered,EFLM31Three.Hard11P032.covered,EFLM31Three.Hard11P064.covered,EFLM31Three.Hard11P096.covered,EFLM31Three.Hard11P128.covered,EFLM31Three.Hard11P160.covered,EFLM31Three.Hard11P192.covered,True.intro⟩
  simpa only [rawFamily,List.map_append,List.toFinset_append] using all b mb a ab
end EFLM31Three.Hard11Result
