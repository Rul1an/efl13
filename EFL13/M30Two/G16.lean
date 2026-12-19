module
public import EFL13.M30Two.Model
public import EFL13.M30Two.P16
@[expose] public section
namespace EFLM30Two.G16
open EFLM30Two.Model EFLM34Overlap EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 32000
def edges : List Edge := [(0,8),(0,9),(1,9),(2,10),(3,10),(4,10),(5,10),(6,10),(7,10)]
theorem all_shapes : GraphOK (family edges) := by
  have eq : family edges = rawFamily [257, 513, 514, 1028, 1032, 1040, 1056, 1088, 1152] := by decide +kernel
  rw [eq]
  exact bound EFLM30Two.P16.models EFLM30Two.P16.all_models (by decide +kernel)
end EFLM30Two.G16
