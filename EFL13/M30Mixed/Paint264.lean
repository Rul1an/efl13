module
public import EFL13.M30Mixed.GeometryPack264
public import EFL13.M30Mixed.GeometryPack268
public import EFL13.M30Mixed.GeometryPack272
public import EFL13.M30Mixed.GeometryPack276
public import EFL13.M30Mixed.GeometryPack280
public import EFL13.M30Mixed.GeometryPack284
@[expose] public section
namespace EFLM30Mixed.Paint264
def sources : List (List Nat) := [Graph264.es,Graph265.es,Graph266.es,Graph267.es,Graph268.es,Graph269.es,Graph270.es,Graph271.es,Graph272.es,Graph273.es,Graph274.es,Graph275.es,Graph276.es,Graph277.es,Graph278.es,Graph279.es,Graph280.es,Graph281.es,Graph282.es,Graph283.es,Graph284.es,Graph285.es,Graph286.es,Graph287.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph264.certified,Graph265.certified,Graph266.certified,Graph267.certified,Graph268.certified,Graph269.certified,Graph270.certified,Graph271.certified,Graph272.certified,Graph273.certified,Graph274.certified,Graph275.certified,Graph276.certified,Graph277.certified,Graph278.certified,Graph279.certified,Graph280.certified,Graph281.certified,Graph282.certified,Graph283.certified,Graph284.certified,Graph285.certified,Graph286.certified,Graph287.certified,True.intro⟩
end EFLM30Mixed.Paint264

