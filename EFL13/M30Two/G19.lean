module
public import EFL13.M30Two.Model
public import EFL13.M30Two.P19
@[expose] public section
namespace EFLM30Two.G19
open EFLM30Two.Model EFLM34Overlap EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 32000
def edges : List Edge := [(0,7),(1,8),(2,9),(0,10),(1,10),(3,10),(4,10),(5,10),(6,10)]
theorem all_shapes : GraphOK (family edges) := by
  have eq : family edges = rawFamily [129, 258, 516, 1025, 1026, 1032, 1040, 1056, 1088] := by decide +kernel
  rw [eq]
  exact bound EFLM30Two.P19.models EFLM30Two.P19.all_models (by decide +kernel)
end EFLM30Two.G19
