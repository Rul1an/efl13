module
public import EFL13.M30Mixed.GeometryPack792
public import EFL13.M30Mixed.GeometryPack796
public import EFL13.M30Mixed.GeometryPack800
public import EFL13.M30Mixed.GeometryPack804
public import EFL13.M30Mixed.GeometryPack808
public import EFL13.M30Mixed.GeometryPack812
@[expose] public section
namespace EFLM30Mixed.Paint792
def sources : List (List Nat) := [Graph792.es,Graph793.es,Graph794.es,Graph795.es,Graph796.es,Graph797.es,Graph798.es,Graph799.es,Graph800.es,Graph801.es,Graph802.es,Graph803.es,Graph804.es,Graph805.es,Graph806.es,Graph807.es,Graph808.es,Graph809.es,Graph810.es,Graph811.es,Graph812.es,Graph813.es,Graph814.es,Graph815.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph792.certified,Graph793.certified,Graph794.certified,Graph795.certified,Graph796.certified,Graph797.certified,Graph798.certified,Graph799.certified,Graph800.certified,Graph801.certified,Graph802.certified,Graph803.certified,Graph804.certified,Graph805.certified,Graph806.certified,Graph807.certified,Graph808.certified,Graph809.certified,Graph810.certified,Graph811.certified,Graph812.certified,Graph813.certified,Graph814.certified,Graph815.certified,True.intro⟩
end EFLM30Mixed.Paint792

