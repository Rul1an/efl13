module
public import EFL13.M30Mixed.GeometryPack624
public import EFL13.M30Mixed.GeometryPack628
public import EFL13.M30Mixed.GeometryPack632
public import EFL13.M30Mixed.GeometryPack636
public import EFL13.M30Mixed.GeometryPack640
public import EFL13.M30Mixed.GeometryPack644
@[expose] public section
namespace EFLM30Mixed.Paint624
def sources : List (List Nat) := [Graph624.es,Graph625.es,Graph626.es,Graph627.es,Graph628.es,Graph629.es,Graph630.es,Graph631.es,Graph632.es,Graph633.es,Graph634.es,Graph635.es,Graph636.es,Graph637.es,Graph638.es,Graph639.es,Graph640.es,Graph641.es,Graph642.es,Graph643.es,Graph644.es,Graph645.es,Graph646.es,Graph647.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph624.certified,Graph625.certified,Graph626.certified,Graph627.certified,Graph628.certified,Graph629.certified,Graph630.certified,Graph631.certified,Graph632.certified,Graph633.certified,Graph634.certified,Graph635.certified,Graph636.certified,Graph637.certified,Graph638.certified,Graph639.certified,Graph640.certified,Graph641.certified,Graph642.certified,Graph643.certified,Graph644.certified,Graph645.certified,Graph646.certified,Graph647.certified,True.intro⟩
end EFLM30Mixed.Paint624

