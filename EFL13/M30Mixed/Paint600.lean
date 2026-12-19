module
public import EFL13.M30Mixed.GeometryPack600
public import EFL13.M30Mixed.GeometryPack604
public import EFL13.M30Mixed.GeometryPack608
public import EFL13.M30Mixed.GeometryPack612
public import EFL13.M30Mixed.GeometryPack616
public import EFL13.M30Mixed.GeometryPack620
@[expose] public section
namespace EFLM30Mixed.Paint600
def sources : List (List Nat) := [Graph600.es,Graph601.es,Graph602.es,Graph603.es,Graph604.es,Graph605.es,Graph606.es,Graph607.es,Graph608.es,Graph609.es,Graph610.es,Graph611.es,Graph612.es,Graph613.es,Graph614.es,Graph615.es,Graph616.es,Graph617.es,Graph618.es,Graph619.es,Graph620.es,Graph621.es,Graph622.es,Graph623.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph600.certified,Graph601.certified,Graph602.certified,Graph603.certified,Graph604.certified,Graph605.certified,Graph606.certified,Graph607.certified,Graph608.certified,Graph609.certified,Graph610.certified,Graph611.certified,Graph612.certified,Graph613.certified,Graph614.certified,Graph615.certified,Graph616.certified,Graph617.certified,Graph618.certified,Graph619.certified,Graph620.certified,Graph621.certified,Graph622.certified,Graph623.certified,True.intro⟩
end EFLM30Mixed.Paint600

