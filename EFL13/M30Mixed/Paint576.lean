module
public import EFL13.M30Mixed.GeometryPack576
public import EFL13.M30Mixed.GeometryPack580
public import EFL13.M30Mixed.GeometryPack584
public import EFL13.M30Mixed.GeometryPack588
public import EFL13.M30Mixed.GeometryPack592
public import EFL13.M30Mixed.GeometryPack596
@[expose] public section
namespace EFLM30Mixed.Paint576
def sources : List (List Nat) := [Graph576.es,Graph577.es,Graph578.es,Graph579.es,Graph580.es,Graph581.es,Graph582.es,Graph583.es,Graph584.es,Graph585.es,Graph586.es,Graph587.es,Graph588.es,Graph589.es,Graph590.es,Graph591.es,Graph592.es,Graph593.es,Graph594.es,Graph595.es,Graph596.es,Graph597.es,Graph598.es,Graph599.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph576.certified,Graph577.certified,Graph578.certified,Graph579.certified,Graph580.certified,Graph581.certified,Graph582.certified,Graph583.certified,Graph584.certified,Graph585.certified,Graph586.certified,Graph587.certified,Graph588.certified,Graph589.certified,Graph590.certified,Graph591.certified,Graph592.certified,Graph593.certified,Graph594.certified,Graph595.certified,Graph596.certified,Graph597.certified,Graph598.certified,Graph599.certified,True.intro⟩
end EFLM30Mixed.Paint576

