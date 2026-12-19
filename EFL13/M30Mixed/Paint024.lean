module
public import EFL13.M30Mixed.Graph024
public import EFL13.M30Mixed.Graph025
public import EFL13.M30Mixed.Graph026
public import EFL13.M30Mixed.Graph027
public import EFL13.M30Mixed.Graph028
public import EFL13.M30Mixed.Graph029
public import EFL13.M30Mixed.Graph030
public import EFL13.M30Mixed.Graph031
public import EFL13.M30Mixed.Graph032
public import EFL13.M30Mixed.Graph033
public import EFL13.M30Mixed.Graph034
public import EFL13.M30Mixed.Graph035
public import EFL13.M30Mixed.Graph036
public import EFL13.M30Mixed.Graph037
public import EFL13.M30Mixed.Graph038
public import EFL13.M30Mixed.Graph039
public import EFL13.M30Mixed.Graph040
public import EFL13.M30Mixed.Graph041
public import EFL13.M30Mixed.Graph042
public import EFL13.M30Mixed.Graph043
public import EFL13.M30Mixed.Graph044
public import EFL13.M30Mixed.Graph045
public import EFL13.M30Mixed.Graph046
public import EFL13.M30Mixed.Graph047
@[expose] public section
namespace EFLM30Mixed.Paint024
def sources : List (List Nat) := [Graph024.es,Graph025.es,Graph026.es,Graph027.es,Graph028.es,Graph029.es,Graph030.es,Graph031.es,Graph032.es,Graph033.es,Graph034.es,Graph035.es,Graph036.es,Graph037.es,Graph038.es,Graph039.es,Graph040.es,Graph041.es,Graph042.es,Graph043.es,Graph044.es,Graph045.es,Graph046.es,Graph047.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph024.certified,Graph025.certified,Graph026.certified,Graph027.certified,Graph028.certified,Graph029.certified,Graph030.certified,Graph031.certified,Graph032.certified,Graph033.certified,Graph034.certified,Graph035.certified,Graph036.certified,Graph037.certified,Graph038.certified,Graph039.certified,Graph040.certified,Graph041.certified,Graph042.certified,Graph043.certified,Graph044.certified,Graph045.certified,Graph046.certified,Graph047.certified,True.intro⟩
end EFLM30Mixed.Paint024

