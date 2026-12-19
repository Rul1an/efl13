module
public import EFL13.M30Mixed.GeometryPack216
public import EFL13.M30Mixed.GeometryPack220
public import EFL13.M30Mixed.GeometryPack224
public import EFL13.M30Mixed.GeometryPack228
public import EFL13.M30Mixed.GeometryPack232
public import EFL13.M30Mixed.GeometryPack236
@[expose] public section
namespace EFLM30Mixed.Paint216
def sources : List (List Nat) := [Graph216.es,Graph217.es,Graph218.es,Graph219.es,Graph220.es,Graph221.es,Graph222.es,Graph223.es,Graph224.es,Graph225.es,Graph226.es,Graph227.es,Graph228.es,Graph229.es,Graph230.es,Graph231.es,Graph232.es,Graph233.es,Graph234.es,Graph235.es,Graph236.es,Graph237.es,Graph238.es,Graph239.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph216.certified,Graph217.certified,Graph218.certified,Graph219.certified,Graph220.certified,Graph221.certified,Graph222.certified,Graph223.certified,Graph224.certified,Graph225.certified,Graph226.certified,Graph227.certified,Graph228.certified,Graph229.certified,Graph230.certified,Graph231.certified,Graph232.certified,Graph233.certified,Graph234.certified,Graph235.certified,Graph236.certified,Graph237.certified,Graph238.certified,Graph239.certified,True.intro⟩
end EFLM30Mixed.Paint216

