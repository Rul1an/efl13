module
public import EFL13.M30Mixed.Graph072
public import EFL13.M30Mixed.Graph073
public import EFL13.M30Mixed.Graph074
public import EFL13.M30Mixed.Graph075
public import EFL13.M30Mixed.Graph076
public import EFL13.M30Mixed.Graph077
public import EFL13.M30Mixed.Graph078
public import EFL13.M30Mixed.Graph079
public import EFL13.M30Mixed.Graph080
public import EFL13.M30Mixed.Graph081
public import EFL13.M30Mixed.Graph082
public import EFL13.M30Mixed.Graph083
public import EFL13.M30Mixed.Graph086
public import EFL13.M30Mixed.Graph087
public import EFL13.M30Mixed.Graph088
public import EFL13.M30Mixed.Graph089
public import EFL13.M30Mixed.Graph090
public import EFL13.M30Mixed.Graph091
public import EFL13.M30Mixed.Graph092
public import EFL13.M30Mixed.Graph093
public import EFL13.M30Mixed.Graph094
public import EFL13.M30Mixed.Graph095
public import EFL13.M30Mixed.GeometryPack084
@[expose] public section
namespace EFLM30Mixed.Paint072
def sources : List (List Nat) := [Graph072.es,Graph073.es,Graph074.es,Graph075.es,Graph076.es,Graph077.es,Graph078.es,Graph079.es,Graph080.es,Graph081.es,Graph082.es,Graph083.es,Graph084.es,Graph085.es,Graph086.es,Graph087.es,Graph088.es,Graph089.es,Graph090.es,Graph091.es,Graph092.es,Graph093.es,Graph094.es,Graph095.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph072.certified,Graph073.certified,Graph074.certified,Graph075.certified,Graph076.certified,Graph077.certified,Graph078.certified,Graph079.certified,Graph080.certified,Graph081.certified,Graph082.certified,Graph083.certified,Graph084.certified,Graph085.certified,Graph086.certified,Graph087.certified,Graph088.certified,Graph089.certified,Graph090.certified,Graph091.certified,Graph092.certified,Graph093.certified,Graph094.certified,Graph095.certified,True.intro⟩
end EFLM30Mixed.Paint072

