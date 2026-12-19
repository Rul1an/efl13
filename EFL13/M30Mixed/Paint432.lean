module
public import EFL13.M30Mixed.GeometryPack432
public import EFL13.M30Mixed.GeometryPack436
public import EFL13.M30Mixed.GeometryPack440
public import EFL13.M30Mixed.GeometryPack444
public import EFL13.M30Mixed.GeometryPack448
public import EFL13.M30Mixed.GeometryPack452
@[expose] public section
namespace EFLM30Mixed.Paint432
def sources : List (List Nat) := [Graph432.es,Graph433.es,Graph434.es,Graph435.es,Graph436.es,Graph437.es,Graph438.es,Graph439.es,Graph440.es,Graph441.es,Graph442.es,Graph443.es,Graph444.es,Graph445.es,Graph446.es,Graph447.es,Graph448.es,Graph449.es,Graph450.es,Graph451.es,Graph452.es,Graph453.es,Graph454.es,Graph455.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph432.certified,Graph433.certified,Graph434.certified,Graph435.certified,Graph436.certified,Graph437.certified,Graph438.certified,Graph439.certified,Graph440.certified,Graph441.certified,Graph442.certified,Graph443.certified,Graph444.certified,Graph445.certified,Graph446.certified,Graph447.certified,Graph448.certified,Graph449.certified,Graph450.certified,Graph451.certified,Graph452.certified,Graph453.certified,Graph454.certified,Graph455.certified,True.intro⟩
end EFLM30Mixed.Paint432

