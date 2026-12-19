module
public import EFL13.M30Mixed.GeometryPack648
public import EFL13.M30Mixed.GeometryPack652
public import EFL13.M30Mixed.GeometryPack656
public import EFL13.M30Mixed.GeometryPack660
public import EFL13.M30Mixed.GeometryPack664
public import EFL13.M30Mixed.GeometryPack668
@[expose] public section
namespace EFLM30Mixed.Paint648
def sources : List (List Nat) := [Graph648.es,Graph649.es,Graph650.es,Graph651.es,Graph652.es,Graph653.es,Graph654.es,Graph655.es,Graph656.es,Graph657.es,Graph658.es,Graph659.es,Graph660.es,Graph661.es,Graph662.es,Graph663.es,Graph664.es,Graph665.es,Graph666.es,Graph667.es,Graph668.es,Graph669.es,Graph670.es,Graph671.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph648.certified,Graph649.certified,Graph650.certified,Graph651.certified,Graph652.certified,Graph653.certified,Graph654.certified,Graph655.certified,Graph656.certified,Graph657.certified,Graph658.certified,Graph659.certified,Graph660.certified,Graph661.certified,Graph662.certified,Graph663.certified,Graph664.certified,Graph665.certified,Graph666.certified,Graph667.certified,Graph668.certified,Graph669.certified,Graph670.certified,Graph671.certified,True.intro⟩
end EFLM30Mixed.Paint648

