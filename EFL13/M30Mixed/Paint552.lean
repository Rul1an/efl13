module
public import EFL13.M30Mixed.GeometryPack552
public import EFL13.M30Mixed.GeometryPack556
public import EFL13.M30Mixed.GeometryPack560
public import EFL13.M30Mixed.GeometryPack564
public import EFL13.M30Mixed.GeometryPack568
public import EFL13.M30Mixed.GeometryPack572
@[expose] public section
namespace EFLM30Mixed.Paint552
def sources : List (List Nat) := [Graph552.es,Graph553.es,Graph554.es,Graph555.es,Graph556.es,Graph557.es,Graph558.es,Graph559.es,Graph560.es,Graph561.es,Graph562.es,Graph563.es,Graph564.es,Graph565.es,Graph566.es,Graph567.es,Graph568.es,Graph569.es,Graph570.es,Graph571.es,Graph572.es,Graph573.es,Graph574.es,Graph575.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph552.certified,Graph553.certified,Graph554.certified,Graph555.certified,Graph556.certified,Graph557.certified,Graph558.certified,Graph559.certified,Graph560.certified,Graph561.certified,Graph562.certified,Graph563.certified,Graph564.certified,Graph565.certified,Graph566.certified,Graph567.certified,Graph568.certified,Graph569.certified,Graph570.certified,Graph571.certified,Graph572.certified,Graph573.certified,Graph574.certified,Graph575.certified,True.intro⟩
end EFLM30Mixed.Paint552

