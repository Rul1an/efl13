module
public import EFL13.M30Mixed.GeometryPack240
public import EFL13.M30Mixed.GeometryPack244
public import EFL13.M30Mixed.GeometryPack248
public import EFL13.M30Mixed.GeometryPack252
public import EFL13.M30Mixed.GeometryPack256
public import EFL13.M30Mixed.GeometryPack260
@[expose] public section
namespace EFLM30Mixed.Paint240
def sources : List (List Nat) := [Graph240.es,Graph241.es,Graph242.es,Graph243.es,Graph244.es,Graph245.es,Graph246.es,Graph247.es,Graph248.es,Graph249.es,Graph250.es,Graph251.es,Graph252.es,Graph253.es,Graph254.es,Graph255.es,Graph256.es,Graph257.es,Graph258.es,Graph259.es,Graph260.es,Graph261.es,Graph262.es,Graph263.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph240.certified,Graph241.certified,Graph242.certified,Graph243.certified,Graph244.certified,Graph245.certified,Graph246.certified,Graph247.certified,Graph248.certified,Graph249.certified,Graph250.certified,Graph251.certified,Graph252.certified,Graph253.certified,Graph254.certified,Graph255.certified,Graph256.certified,Graph257.certified,Graph258.certified,Graph259.certified,Graph260.certified,Graph261.certified,Graph262.certified,Graph263.certified,True.intro⟩
end EFLM30Mixed.Paint240

