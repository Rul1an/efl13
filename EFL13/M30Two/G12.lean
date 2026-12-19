module
public import EFL13.M30Two.Model
public import EFL13.M30Two.P12
@[expose] public section
namespace EFLM30Two.G12
open EFLM30Two.Model EFLM34Overlap EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 32000
def edges : List Edge := [(0,7),(1,8),(2,8),(0,9),(3,9),(4,9),(5,9),(6,9),(7,9)]
theorem all_shapes : GraphOK (family edges) := by
  have eq : family edges = rawFamily [129, 258, 260, 513, 520, 528, 544, 576, 640] := by decide +kernel
  rw [eq]
  exact bound EFLM30Two.P12.models EFLM30Two.P12.all_models (by decide +kernel)
end EFLM30Two.G12
