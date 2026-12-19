module
public import EFL13.M30Mixed.GeometryPack288
public import EFL13.M30Mixed.GeometryPack292
public import EFL13.M30Mixed.GeometryPack296
public import EFL13.M30Mixed.GeometryPack300
public import EFL13.M30Mixed.GeometryPack304
public import EFL13.M30Mixed.GeometryPack308
@[expose] public section
namespace EFLM30Mixed.Paint288
def sources : List (List Nat) := [Graph288.es,Graph289.es,Graph290.es,Graph291.es,Graph292.es,Graph293.es,Graph294.es,Graph295.es,Graph296.es,Graph297.es,Graph298.es,Graph299.es,Graph300.es,Graph301.es,Graph302.es,Graph303.es,Graph304.es,Graph305.es,Graph306.es,Graph307.es,Graph308.es,Graph309.es,Graph310.es,Graph311.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph288.certified,Graph289.certified,Graph290.certified,Graph291.certified,Graph292.certified,Graph293.certified,Graph294.certified,Graph295.certified,Graph296.certified,Graph297.certified,Graph298.certified,Graph299.certified,Graph300.certified,Graph301.certified,Graph302.certified,Graph303.certified,Graph304.certified,Graph305.certified,Graph306.certified,Graph307.certified,Graph308.certified,Graph309.certified,Graph310.certified,Graph311.certified,True.intro⟩
end EFLM30Mixed.Paint288

