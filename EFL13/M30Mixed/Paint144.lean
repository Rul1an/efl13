module
public import EFL13.M30Mixed.GeometryPack144
public import EFL13.M30Mixed.GeometryPack148
public import EFL13.M30Mixed.GeometryPack152
public import EFL13.M30Mixed.GeometryPack156
public import EFL13.M30Mixed.GeometryPack160
public import EFL13.M30Mixed.GeometryPack164
@[expose] public section
namespace EFLM30Mixed.Paint144
def sources : List (List Nat) := [Graph144.es,Graph145.es,Graph146.es,Graph147.es,Graph148.es,Graph149.es,Graph150.es,Graph151.es,Graph152.es,Graph153.es,Graph154.es,Graph155.es,Graph156.es,Graph157.es,Graph158.es,Graph159.es,Graph160.es,Graph161.es,Graph162.es,Graph163.es,Graph164.es,Graph165.es,Graph166.es,Graph167.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph144.certified,Graph145.certified,Graph146.certified,Graph147.certified,Graph148.certified,Graph149.certified,Graph150.certified,Graph151.certified,Graph152.certified,Graph153.certified,Graph154.certified,Graph155.certified,Graph156.certified,Graph157.certified,Graph158.certified,Graph159.certified,Graph160.certified,Graph161.certified,Graph162.certified,Graph163.certified,Graph164.certified,Graph165.certified,Graph166.certified,Graph167.certified,True.intro⟩
end EFLM30Mixed.Paint144

