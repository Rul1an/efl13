module
public import EFL13.M30Mixed.GeometryPack120
public import EFL13.M30Mixed.GeometryPack124
public import EFL13.M30Mixed.GeometryPack128
public import EFL13.M30Mixed.GeometryPack132
public import EFL13.M30Mixed.GeometryPack136
public import EFL13.M30Mixed.GeometryPack140
@[expose] public section
namespace EFLM30Mixed.Paint120
def sources : List (List Nat) := [Graph120.es,Graph121.es,Graph122.es,Graph123.es,Graph124.es,Graph125.es,Graph126.es,Graph127.es,Graph128.es,Graph129.es,Graph130.es,Graph131.es,Graph132.es,Graph133.es,Graph134.es,Graph135.es,Graph136.es,Graph137.es,Graph138.es,Graph139.es,Graph140.es,Graph141.es,Graph142.es,Graph143.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph120.certified,Graph121.certified,Graph122.certified,Graph123.certified,Graph124.certified,Graph125.certified,Graph126.certified,Graph127.certified,Graph128.certified,Graph129.certified,Graph130.certified,Graph131.certified,Graph132.certified,Graph133.certified,Graph134.certified,Graph135.certified,Graph136.certified,Graph137.certified,Graph138.certified,Graph139.certified,Graph140.certified,Graph141.certified,Graph142.certified,Graph143.certified,True.intro⟩
end EFLM30Mixed.Paint120

