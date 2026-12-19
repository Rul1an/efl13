module
public import EFL13.M30Mixed.GeometryPack504
public import EFL13.M30Mixed.GeometryPack508
public import EFL13.M30Mixed.GeometryPack512
public import EFL13.M30Mixed.GeometryPack516
public import EFL13.M30Mixed.GeometryPack520
public import EFL13.M30Mixed.GeometryPack524
@[expose] public section
namespace EFLM30Mixed.Paint504
def sources : List (List Nat) := [Graph504.es,Graph505.es,Graph506.es,Graph507.es,Graph508.es,Graph509.es,Graph510.es,Graph511.es,Graph512.es,Graph513.es,Graph514.es,Graph515.es,Graph516.es,Graph517.es,Graph518.es,Graph519.es,Graph520.es,Graph521.es,Graph522.es,Graph523.es,Graph524.es,Graph525.es,Graph526.es,Graph527.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph504.certified,Graph505.certified,Graph506.certified,Graph507.certified,Graph508.certified,Graph509.certified,Graph510.certified,Graph511.certified,Graph512.certified,Graph513.certified,Graph514.certified,Graph515.certified,Graph516.certified,Graph517.certified,Graph518.certified,Graph519.certified,Graph520.certified,Graph521.certified,Graph522.certified,Graph523.certified,Graph524.certified,Graph525.certified,Graph526.certified,Graph527.certified,True.intro⟩
end EFLM30Mixed.Paint504

