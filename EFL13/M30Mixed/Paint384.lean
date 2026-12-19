module
public import EFL13.M30Mixed.GeometryPack384
public import EFL13.M30Mixed.GeometryPack388
public import EFL13.M30Mixed.GeometryPack392
public import EFL13.M30Mixed.GeometryPack396
public import EFL13.M30Mixed.GeometryPack400
public import EFL13.M30Mixed.GeometryPack404
@[expose] public section
namespace EFLM30Mixed.Paint384
def sources : List (List Nat) := [Graph384.es,Graph385.es,Graph386.es,Graph387.es,Graph388.es,Graph389.es,Graph390.es,Graph391.es,Graph392.es,Graph393.es,Graph394.es,Graph395.es,Graph396.es,Graph397.es,Graph398.es,Graph399.es,Graph400.es,Graph401.es,Graph402.es,Graph403.es,Graph404.es,Graph405.es,Graph406.es,Graph407.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph384.certified,Graph385.certified,Graph386.certified,Graph387.certified,Graph388.certified,Graph389.certified,Graph390.certified,Graph391.certified,Graph392.certified,Graph393.certified,Graph394.certified,Graph395.certified,Graph396.certified,Graph397.certified,Graph398.certified,Graph399.certified,Graph400.certified,Graph401.certified,Graph402.certified,Graph403.certified,Graph404.certified,Graph405.certified,Graph406.certified,Graph407.certified,True.intro⟩
end EFLM30Mixed.Paint384

