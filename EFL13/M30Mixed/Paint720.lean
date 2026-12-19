module
public import EFL13.M30Mixed.GeometryPack720
public import EFL13.M30Mixed.GeometryPack724
public import EFL13.M30Mixed.GeometryPack728
public import EFL13.M30Mixed.GeometryPack732
public import EFL13.M30Mixed.GeometryPack736
public import EFL13.M30Mixed.GeometryPack740
@[expose] public section
namespace EFLM30Mixed.Paint720
def sources : List (List Nat) := [Graph720.es,Graph721.es,Graph722.es,Graph723.es,Graph724.es,Graph725.es,Graph726.es,Graph727.es,Graph728.es,Graph729.es,Graph730.es,Graph731.es,Graph732.es,Graph733.es,Graph734.es,Graph735.es,Graph736.es,Graph737.es,Graph738.es,Graph739.es,Graph740.es,Graph741.es,Graph742.es,Graph743.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph720.certified,Graph721.certified,Graph722.certified,Graph723.certified,Graph724.certified,Graph725.certified,Graph726.certified,Graph727.certified,Graph728.certified,Graph729.certified,Graph730.certified,Graph731.certified,Graph732.certified,Graph733.certified,Graph734.certified,Graph735.certified,Graph736.certified,Graph737.certified,Graph738.certified,Graph739.certified,Graph740.certified,Graph741.certified,Graph742.certified,Graph743.certified,True.intro⟩
end EFLM30Mixed.Paint720

