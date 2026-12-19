module
public import EFL13.M30Mixed.GeometryPack360
public import EFL13.M30Mixed.GeometryPack364
public import EFL13.M30Mixed.GeometryPack368
public import EFL13.M30Mixed.GeometryPack372
public import EFL13.M30Mixed.GeometryPack376
public import EFL13.M30Mixed.GeometryPack380
@[expose] public section
namespace EFLM30Mixed.Paint360
def sources : List (List Nat) := [Graph360.es,Graph361.es,Graph362.es,Graph363.es,Graph364.es,Graph365.es,Graph366.es,Graph367.es,Graph368.es,Graph369.es,Graph370.es,Graph371.es,Graph372.es,Graph373.es,Graph374.es,Graph375.es,Graph376.es,Graph377.es,Graph378.es,Graph379.es,Graph380.es,Graph381.es,Graph382.es,Graph383.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph360.certified,Graph361.certified,Graph362.certified,Graph363.certified,Graph364.certified,Graph365.certified,Graph366.certified,Graph367.certified,Graph368.certified,Graph369.certified,Graph370.certified,Graph371.certified,Graph372.certified,Graph373.certified,Graph374.certified,Graph375.certified,Graph376.certified,Graph377.certified,Graph378.certified,Graph379.certified,Graph380.certified,Graph381.certified,Graph382.certified,Graph383.certified,True.intro⟩
end EFLM30Mixed.Paint360

