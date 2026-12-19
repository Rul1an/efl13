module
public import EFL13.M30Mixed.GeometryPack312
public import EFL13.M30Mixed.GeometryPack316
public import EFL13.M30Mixed.GeometryPack320
public import EFL13.M30Mixed.GeometryPack324
public import EFL13.M30Mixed.GeometryPack328
public import EFL13.M30Mixed.GeometryPack332
@[expose] public section
namespace EFLM30Mixed.Paint312
def sources : List (List Nat) := [Graph312.es,Graph313.es,Graph314.es,Graph315.es,Graph316.es,Graph317.es,Graph318.es,Graph319.es,Graph320.es,Graph321.es,Graph322.es,Graph323.es,Graph324.es,Graph325.es,Graph326.es,Graph327.es,Graph328.es,Graph329.es,Graph330.es,Graph331.es,Graph332.es,Graph333.es,Graph334.es,Graph335.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph312.certified,Graph313.certified,Graph314.certified,Graph315.certified,Graph316.certified,Graph317.certified,Graph318.certified,Graph319.certified,Graph320.certified,Graph321.certified,Graph322.certified,Graph323.certified,Graph324.certified,Graph325.certified,Graph326.certified,Graph327.certified,Graph328.certified,Graph329.certified,Graph330.certified,Graph331.certified,Graph332.certified,Graph333.certified,Graph334.certified,Graph335.certified,True.intro⟩
end EFLM30Mixed.Paint312

