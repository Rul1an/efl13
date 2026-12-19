module
public import EFL13.M30Mixed.GeometryPack408
public import EFL13.M30Mixed.GeometryPack412
public import EFL13.M30Mixed.GeometryPack416
public import EFL13.M30Mixed.GeometryPack420
public import EFL13.M30Mixed.GeometryPack424
public import EFL13.M30Mixed.GeometryPack428
@[expose] public section
namespace EFLM30Mixed.Paint408
def sources : List (List Nat) := [Graph408.es,Graph409.es,Graph410.es,Graph411.es,Graph412.es,Graph413.es,Graph414.es,Graph415.es,Graph416.es,Graph417.es,Graph418.es,Graph419.es,Graph420.es,Graph421.es,Graph422.es,Graph423.es,Graph424.es,Graph425.es,Graph426.es,Graph427.es,Graph428.es,Graph429.es,Graph430.es,Graph431.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph408.certified,Graph409.certified,Graph410.certified,Graph411.certified,Graph412.certified,Graph413.certified,Graph414.certified,Graph415.certified,Graph416.certified,Graph417.certified,Graph418.certified,Graph419.certified,Graph420.certified,Graph421.certified,Graph422.certified,Graph423.certified,Graph424.certified,Graph425.certified,Graph426.certified,Graph427.certified,Graph428.certified,Graph429.certified,Graph430.certified,Graph431.certified,True.intro⟩
end EFLM30Mixed.Paint408

