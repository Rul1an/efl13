module
public import EFL13.M30Mixed.GeometryPack696
public import EFL13.M30Mixed.GeometryPack700
public import EFL13.M30Mixed.GeometryPack704
public import EFL13.M30Mixed.GeometryPack708
public import EFL13.M30Mixed.GeometryPack712
public import EFL13.M30Mixed.GeometryPack716
@[expose] public section
namespace EFLM30Mixed.Paint696
def sources : List (List Nat) := [Graph696.es,Graph697.es,Graph698.es,Graph699.es,Graph700.es,Graph701.es,Graph702.es,Graph703.es,Graph704.es,Graph705.es,Graph706.es,Graph707.es,Graph708.es,Graph709.es,Graph710.es,Graph711.es,Graph712.es,Graph713.es,Graph714.es,Graph715.es,Graph716.es,Graph717.es,Graph718.es,Graph719.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph696.certified,Graph697.certified,Graph698.certified,Graph699.certified,Graph700.certified,Graph701.certified,Graph702.certified,Graph703.certified,Graph704.certified,Graph705.certified,Graph706.certified,Graph707.certified,Graph708.certified,Graph709.certified,Graph710.certified,Graph711.certified,Graph712.certified,Graph713.certified,Graph714.certified,Graph715.certified,Graph716.certified,Graph717.certified,Graph718.certified,Graph719.certified,True.intro⟩
end EFLM30Mixed.Paint696

