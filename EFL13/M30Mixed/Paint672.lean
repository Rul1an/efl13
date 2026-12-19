module
public import EFL13.M30Mixed.GeometryPack672
public import EFL13.M30Mixed.GeometryPack676
public import EFL13.M30Mixed.GeometryPack680
public import EFL13.M30Mixed.GeometryPack684
public import EFL13.M30Mixed.GeometryPack688
public import EFL13.M30Mixed.GeometryPack692
@[expose] public section
namespace EFLM30Mixed.Paint672
def sources : List (List Nat) := [Graph672.es,Graph673.es,Graph674.es,Graph675.es,Graph676.es,Graph677.es,Graph678.es,Graph679.es,Graph680.es,Graph681.es,Graph682.es,Graph683.es,Graph684.es,Graph685.es,Graph686.es,Graph687.es,Graph688.es,Graph689.es,Graph690.es,Graph691.es,Graph692.es,Graph693.es,Graph694.es,Graph695.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph672.certified,Graph673.certified,Graph674.certified,Graph675.certified,Graph676.certified,Graph677.certified,Graph678.certified,Graph679.certified,Graph680.certified,Graph681.certified,Graph682.certified,Graph683.certified,Graph684.certified,Graph685.certified,Graph686.certified,Graph687.certified,Graph688.certified,Graph689.certified,Graph690.certified,Graph691.certified,Graph692.certified,Graph693.certified,Graph694.certified,Graph695.certified,True.intro⟩
end EFLM30Mixed.Paint672

