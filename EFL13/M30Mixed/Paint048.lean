module
public import EFL13.M30Mixed.Graph048
public import EFL13.M30Mixed.Graph049
public import EFL13.M30Mixed.Graph050
public import EFL13.M30Mixed.Graph051
public import EFL13.M30Mixed.Graph052
public import EFL13.M30Mixed.Graph053
public import EFL13.M30Mixed.Graph054
public import EFL13.M30Mixed.Graph055
public import EFL13.M30Mixed.Graph056
public import EFL13.M30Mixed.Graph057
public import EFL13.M30Mixed.Graph058
public import EFL13.M30Mixed.Graph059
public import EFL13.M30Mixed.Graph060
public import EFL13.M30Mixed.Graph061
public import EFL13.M30Mixed.Graph062
public import EFL13.M30Mixed.Graph063
public import EFL13.M30Mixed.Graph064
public import EFL13.M30Mixed.Graph065
public import EFL13.M30Mixed.Graph066
public import EFL13.M30Mixed.Graph067
public import EFL13.M30Mixed.Graph068
public import EFL13.M30Mixed.Graph069
public import EFL13.M30Mixed.Graph070
public import EFL13.M30Mixed.GeometryPack068
@[expose] public section
namespace EFLM30Mixed.Paint048
def sources : List (List Nat) := [Graph048.es,Graph049.es,Graph050.es,Graph051.es,Graph052.es,Graph053.es,Graph054.es,Graph055.es,Graph056.es,Graph057.es,Graph058.es,Graph059.es,Graph060.es,Graph061.es,Graph062.es,Graph063.es,Graph064.es,Graph065.es,Graph066.es,Graph067.es,Graph068.es,Graph069.es,Graph070.es,Graph071.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph048.certified,Graph049.certified,Graph050.certified,Graph051.certified,Graph052.certified,Graph053.certified,Graph054.certified,Graph055.certified,Graph056.certified,Graph057.certified,Graph058.certified,Graph059.certified,Graph060.certified,Graph061.certified,Graph062.certified,Graph063.certified,Graph064.certified,Graph065.certified,Graph066.certified,Graph067.certified,Graph068.certified,Graph069.certified,Graph070.certified,Graph071.certified,True.intro⟩
end EFLM30Mixed.Paint048

