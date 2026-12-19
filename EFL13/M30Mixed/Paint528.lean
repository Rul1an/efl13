module
public import EFL13.M30Mixed.GeometryPack528
public import EFL13.M30Mixed.GeometryPack532
public import EFL13.M30Mixed.GeometryPack536
public import EFL13.M30Mixed.GeometryPack540
public import EFL13.M30Mixed.GeometryPack544
public import EFL13.M30Mixed.GeometryPack548
@[expose] public section
namespace EFLM30Mixed.Paint528
def sources : List (List Nat) := [Graph528.es,Graph529.es,Graph530.es,Graph531.es,Graph532.es,Graph533.es,Graph534.es,Graph535.es,Graph536.es,Graph537.es,Graph538.es,Graph539.es,Graph540.es,Graph541.es,Graph542.es,Graph543.es,Graph544.es,Graph545.es,Graph546.es,Graph547.es,Graph548.es,Graph549.es,Graph550.es,Graph551.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph528.certified,Graph529.certified,Graph530.certified,Graph531.certified,Graph532.certified,Graph533.certified,Graph534.certified,Graph535.certified,Graph536.certified,Graph537.certified,Graph538.certified,Graph539.certified,Graph540.certified,Graph541.certified,Graph542.certified,Graph543.certified,Graph544.certified,Graph545.certified,Graph546.certified,Graph547.certified,Graph548.certified,Graph549.certified,Graph550.certified,Graph551.certified,True.intro⟩
end EFLM30Mixed.Paint528

