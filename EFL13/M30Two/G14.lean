module
public import EFL13.M30Two.Model
public import EFL13.M30Two.P14
@[expose] public section
namespace EFLM30Two.G14
open EFLM30Two.Model EFLM34Overlap EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 32000
def edges : List Edge := [(0,6),(1,7),(2,8),(0,9),(1,9),(2,9),(3,9),(4,9),(5,9)]
theorem all_shapes : GraphOK (family edges) := by
  have eq : family edges = rawFamily [65, 130, 260, 513, 514, 516, 520, 528, 544] := by decide +kernel
  rw [eq]
  exact bound EFLM30Two.P14.models EFLM30Two.P14.all_models (by decide +kernel)
end EFLM30Two.G14
