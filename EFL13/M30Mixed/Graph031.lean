module
public import EFL13.M36Census.Batch
public import EFL13.M30Mixed.Links
public import EFL13.M30Mixed.FiveTable
public import EFL13.M30Mixed.Rows00000N32
@[expose] public section
namespace EFLM30Mixed.Graph031
open Finset EFLMask EFLRestColours EFLMixedPairs
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def es : List Nat := [1025, 1026, 2049, 2050, 3072, 4100, 4104, 4112, 4128, 5120, 6144]
def q : Nat := 60
private def sites : List Site := [⟨0,[1025, 2049],10⟩,⟨1,[1026, 2050],10⟩,⟨2,[4100, 60],8⟩,⟨3,[4104, 60],8⟩,⟨4,[4112, 60],8⟩,⟨5,[4128, 60],8⟩,⟨6,[],12⟩,⟨7,[],12⟩,⟨8,[],12⟩,⟨9,[],12⟩,⟨10,[1025, 1026, 3072, 5120],8⟩,⟨11,[2049, 2050, 3072, 6144],8⟩,⟨12,[4100, 4104, 4112, 4128, 5120, 6144],6⟩]
private def targets : List Nat := [5056]
private def rows : List Link := [⟨5056,5056,0,0⟩]
private theorem colored : ∀ f ∈ targets, Sol (es ++ [q,f]) := by
  apply EFLM36Census.mem_every
  exact ⟨case28,True.intro⟩
theorem certified : GraphSol (rawFamily es) := by
  apply graph_of_placements es q sites (by decide +kernel) (by decide +kernel)
  have eq : choices es q sites = rows.map Link.src := by
    rw [choices,table_exact]
    decide +kernel
  rw [eq]
  exact links_sound es q targets rows colored (by decide +kernel)
end EFLM30Mixed.Graph031
