module
public import EFL13.M30Mixed.GeometryPack336
public import EFL13.M30Mixed.GeometryPack340
public import EFL13.M30Mixed.GeometryPack344
public import EFL13.M30Mixed.GeometryPack348
public import EFL13.M30Mixed.GeometryPack352
public import EFL13.M30Mixed.GeometryPack356
@[expose] public section
namespace EFLM30Mixed.Paint336
def sources : List (List Nat) := [Graph336.es,Graph337.es,Graph338.es,Graph339.es,Graph340.es,Graph341.es,Graph342.es,Graph343.es,Graph344.es,Graph345.es,Graph346.es,Graph347.es,Graph348.es,Graph349.es,Graph350.es,Graph351.es,Graph352.es,Graph353.es,Graph354.es,Graph355.es,Graph356.es,Graph357.es,Graph358.es,Graph359.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph336.certified,Graph337.certified,Graph338.certified,Graph339.certified,Graph340.certified,Graph341.certified,Graph342.certified,Graph343.certified,Graph344.certified,Graph345.certified,Graph346.certified,Graph347.certified,Graph348.certified,Graph349.certified,Graph350.certified,Graph351.certified,Graph352.certified,Graph353.certified,Graph354.certified,Graph355.certified,Graph356.certified,Graph357.certified,Graph358.certified,Graph359.certified,True.intro⟩
end EFLM30Mixed.Paint336

