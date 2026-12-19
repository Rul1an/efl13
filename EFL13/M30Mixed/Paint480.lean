module
public import EFL13.M30Mixed.GeometryPack480
public import EFL13.M30Mixed.GeometryPack484
public import EFL13.M30Mixed.GeometryPack488
public import EFL13.M30Mixed.GeometryPack492
public import EFL13.M30Mixed.GeometryPack496
public import EFL13.M30Mixed.GeometryPack500
@[expose] public section
namespace EFLM30Mixed.Paint480
def sources : List (List Nat) := [Graph480.es,Graph481.es,Graph482.es,Graph483.es,Graph484.es,Graph485.es,Graph486.es,Graph487.es,Graph488.es,Graph489.es,Graph490.es,Graph491.es,Graph492.es,Graph493.es,Graph494.es,Graph495.es,Graph496.es,Graph497.es,Graph498.es,Graph499.es,Graph500.es,Graph501.es,Graph502.es,Graph503.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph480.certified,Graph481.certified,Graph482.certified,Graph483.certified,Graph484.certified,Graph485.certified,Graph486.certified,Graph487.certified,Graph488.certified,Graph489.certified,Graph490.certified,Graph491.certified,Graph492.certified,Graph493.certified,Graph494.certified,Graph495.certified,Graph496.certified,Graph497.certified,Graph498.certified,Graph499.certified,Graph500.certified,Graph501.certified,Graph502.certified,Graph503.certified,True.intro⟩
end EFLM30Mixed.Paint480

