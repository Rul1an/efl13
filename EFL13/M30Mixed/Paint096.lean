module
public import EFL13.M30Mixed.Graph096
public import EFL13.M30Mixed.Graph097
public import EFL13.M30Mixed.Graph098
public import EFL13.M30Mixed.Graph099
public import EFL13.M30Mixed.Graph102
public import EFL13.M30Mixed.Graph103
public import EFL13.M30Mixed.Graph104
public import EFL13.M30Mixed.Graph105
public import EFL13.M30Mixed.GeometryPack100
public import EFL13.M30Mixed.GeometryPack104
public import EFL13.M30Mixed.GeometryPack108
public import EFL13.M30Mixed.GeometryPack112
public import EFL13.M30Mixed.GeometryPack116
@[expose] public section
namespace EFLM30Mixed.Paint096
def sources : List (List Nat) := [Graph096.es,Graph097.es,Graph098.es,Graph099.es,Graph100.es,Graph101.es,Graph102.es,Graph103.es,Graph104.es,Graph105.es,Graph106.es,Graph107.es,Graph108.es,Graph109.es,Graph110.es,Graph111.es,Graph112.es,Graph113.es,Graph114.es,Graph115.es,Graph116.es,Graph117.es,Graph118.es,Graph119.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph096.certified,Graph097.certified,Graph098.certified,Graph099.certified,Graph100.certified,Graph101.certified,Graph102.certified,Graph103.certified,Graph104.certified,Graph105.certified,Graph106.certified,Graph107.certified,Graph108.certified,Graph109.certified,Graph110.certified,Graph111.certified,Graph112.certified,Graph113.certified,Graph114.certified,Graph115.certified,Graph116.certified,Graph117.certified,Graph118.certified,Graph119.certified,True.intro⟩
end EFLM30Mixed.Paint096

