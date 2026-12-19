module
public import EFL13.M30Mixed.GeometryPack768
public import EFL13.M30Mixed.GeometryPack772
public import EFL13.M30Mixed.GeometryPack776
public import EFL13.M30Mixed.GeometryPack780
public import EFL13.M30Mixed.GeometryPack784
public import EFL13.M30Mixed.GeometryPack788
@[expose] public section
namespace EFLM30Mixed.Paint768
def sources : List (List Nat) := [Graph768.es,Graph769.es,Graph770.es,Graph771.es,Graph772.es,Graph773.es,Graph774.es,Graph775.es,Graph776.es,Graph777.es,Graph778.es,Graph779.es,Graph780.es,Graph781.es,Graph782.es,Graph783.es,Graph784.es,Graph785.es,Graph786.es,Graph787.es,Graph788.es,Graph789.es,Graph790.es,Graph791.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph768.certified,Graph769.certified,Graph770.certified,Graph771.certified,Graph772.certified,Graph773.certified,Graph774.certified,Graph775.certified,Graph776.certified,Graph777.certified,Graph778.certified,Graph779.certified,Graph780.certified,Graph781.certified,Graph782.certified,Graph783.certified,Graph784.certified,Graph785.certified,Graph786.certified,Graph787.certified,Graph788.certified,Graph789.certified,Graph790.certified,Graph791.certified,True.intro⟩
end EFLM30Mixed.Paint768

