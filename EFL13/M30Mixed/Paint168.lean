module
public import EFL13.M30Mixed.GeometryPack168
public import EFL13.M30Mixed.GeometryPack172
public import EFL13.M30Mixed.GeometryPack176
public import EFL13.M30Mixed.GeometryPack180
public import EFL13.M30Mixed.GeometryPack184
public import EFL13.M30Mixed.GeometryPack188
@[expose] public section
namespace EFLM30Mixed.Paint168
def sources : List (List Nat) := [Graph168.es,Graph169.es,Graph170.es,Graph171.es,Graph172.es,Graph173.es,Graph174.es,Graph175.es,Graph176.es,Graph177.es,Graph178.es,Graph179.es,Graph180.es,Graph181.es,Graph182.es,Graph183.es,Graph184.es,Graph185.es,Graph186.es,Graph187.es,Graph188.es,Graph189.es,Graph190.es,Graph191.es]
theorem paint : ∀ es ∈ sources, GraphSol (EFLRestColours.rawFamily es) := by
  apply EFLM36Census.mem_every
  exact ⟨Graph168.certified,Graph169.certified,Graph170.certified,Graph171.certified,Graph172.certified,Graph173.certified,Graph174.certified,Graph175.certified,Graph176.certified,Graph177.certified,Graph178.certified,Graph179.certified,Graph180.certified,Graph181.certified,Graph182.certified,Graph183.certified,Graph184.certified,Graph185.certified,Graph186.certified,Graph187.certified,Graph188.certified,Graph189.certified,Graph190.certified,Graph191.certified,True.intro⟩
end EFLM30Mixed.Paint168

