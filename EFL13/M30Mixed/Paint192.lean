module
public import EFL13.M30Mixed.GeometryPack192
public import EFL13.M30Mixed.GeometryPack196
public import EFL13.M30Mixed.GeometryPack200
public import EFL13.M30Mixed.GeometryPack204
public import EFL13.M30Mixed.GeometryPack208
public import EFL13.M30Mixed.GeometryPack212
@[expose] public section
namespace EFLM30Mixed.Paint192
def sources : List (List Nat) := [Graph192.es,Graph193.es,Graph194.es,Graph195.es,Graph196.es,Graph197.es,Graph198.es,Graph199.es,Graph200.es,Graph201.es,Graph202.es,Graph203.es,Graph204.es,Graph205.es,Graph206.es,Graph207.es,Graph208.es,Graph209.es,Graph210.es,Graph211.es,Graph212.es,Graph213.es,Graph214.es,Graph215.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph192.certified,Graph193.certified,Graph194.certified,Graph195.certified,Graph196.certified,Graph197.certified,Graph198.certified,Graph199.certified,Graph200.certified,Graph201.certified,Graph202.certified,Graph203.certified,Graph204.certified,Graph205.certified,Graph206.certified,Graph207.certified,Graph208.certified,Graph209.certified,Graph210.certified,Graph211.certified,Graph212.certified,Graph213.certified,Graph214.certified,Graph215.certified,True.intro⟩
end EFLM30Mixed.Paint192

