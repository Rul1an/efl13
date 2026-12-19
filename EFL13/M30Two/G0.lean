module
public import EFL13.M30Two.Model
public import EFL13.M30Two.P0
@[expose] public section
namespace EFLM30Two.G0
open EFLM30Two.Model EFLM34Overlap EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 32000
def edges : List Edge := [(0,7),(0,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8)]
theorem all_shapes : GraphOK (family edges) := by
  have eq : family edges = rawFamily [129, 257, 258, 260, 264, 272, 288, 320, 384] := by decide +kernel
  rw [eq]
  exact bound EFLM30Two.P0.models EFLM30Two.P0.all_models (by decide +kernel)
end EFLM30Two.G0
