module
public import EFL13.M30Two.Model
public import EFL13.M30Two.P18
@[expose] public section
namespace EFLM30Two.G18
open EFLM30Two.Model EFLM34Overlap EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 32000
def edges : List Edge := [(0,8),(1,9),(2,9),(1,10),(3,10),(4,10),(5,10),(6,10),(7,10)]
theorem all_shapes : GraphOK (family edges) := by
  have eq : family edges = rawFamily [257, 514, 516, 1026, 1032, 1040, 1056, 1088, 1152] := by decide +kernel
  rw [eq]
  exact bound EFLM30Two.P18.models EFLM30Two.P18.all_models (by decide +kernel)
end EFLM30Two.G18
