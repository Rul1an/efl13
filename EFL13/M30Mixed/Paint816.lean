module
public import EFL13.M30Mixed.GeometryPack816
@[expose] public section
namespace EFLM30Mixed.Paint816
def sources : List (List Nat) := [Graph816.es,Graph817.es,Graph818.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph816.certified,Graph817.certified,Graph818.certified,True.intro⟩
end EFLM30Mixed.Paint816

