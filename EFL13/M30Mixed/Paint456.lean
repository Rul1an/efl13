module
public import EFL13.M30Mixed.GeometryPack456
public import EFL13.M30Mixed.GeometryPack460
public import EFL13.M30Mixed.GeometryPack464
public import EFL13.M30Mixed.GeometryPack468
public import EFL13.M30Mixed.GeometryPack472
public import EFL13.M30Mixed.GeometryPack476
@[expose] public section
namespace EFLM30Mixed.Paint456
def sources : List (List Nat) := [Graph456.es,Graph457.es,Graph458.es,Graph459.es,Graph460.es,Graph461.es,Graph462.es,Graph463.es,Graph464.es,Graph465.es,Graph466.es,Graph467.es,Graph468.es,Graph469.es,Graph470.es,Graph471.es,Graph472.es,Graph473.es,Graph474.es,Graph475.es,Graph476.es,Graph477.es,Graph478.es,Graph479.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph456.certified,Graph457.certified,Graph458.certified,Graph459.certified,Graph460.certified,Graph461.certified,Graph462.certified,Graph463.certified,Graph464.certified,Graph465.certified,Graph466.certified,Graph467.certified,Graph468.certified,Graph469.certified,Graph470.certified,Graph471.certified,Graph472.certified,Graph473.certified,Graph474.certified,Graph475.certified,Graph476.certified,Graph477.certified,Graph478.certified,Graph479.certified,True.intro⟩
end EFLM30Mixed.Paint456

