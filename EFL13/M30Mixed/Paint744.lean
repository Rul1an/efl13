module
public import EFL13.M30Mixed.GeometryPack744
public import EFL13.M30Mixed.GeometryPack748
public import EFL13.M30Mixed.GeometryPack752
public import EFL13.M30Mixed.GeometryPack756
public import EFL13.M30Mixed.GeometryPack760
public import EFL13.M30Mixed.GeometryPack764
@[expose] public section
namespace EFLM30Mixed.Paint744
def sources : List (List Nat) := [Graph744.es,Graph745.es,Graph746.es,Graph747.es,Graph748.es,Graph749.es,Graph750.es,Graph751.es,Graph752.es,Graph753.es,Graph754.es,Graph755.es,Graph756.es,Graph757.es,Graph758.es,Graph759.es,Graph760.es,Graph761.es,Graph762.es,Graph763.es,Graph764.es,Graph765.es,Graph766.es,Graph767.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph744.certified,Graph745.certified,Graph746.certified,Graph747.certified,Graph748.certified,Graph749.certified,Graph750.certified,Graph751.certified,Graph752.certified,Graph753.certified,Graph754.certified,Graph755.certified,Graph756.certified,Graph757.certified,Graph758.certified,Graph759.certified,Graph760.certified,Graph761.certified,Graph762.certified,Graph763.certified,Graph764.certified,Graph765.certified,Graph766.certified,Graph767.certified,True.intro⟩
end EFLM30Mixed.Paint744

