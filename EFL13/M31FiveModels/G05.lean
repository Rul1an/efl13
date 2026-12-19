module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G05
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 2),(1, 3),(0, 4),(2, 4),(0, 5),(1, 5),(2, 5),(0, 6),(2, 6),(3, 6),(5, 6)]
def rules : List Rule := [⟨{},⟨[],[(1, 3),(1, 5),(3, 6),(5, 6),(0, 5),(0, 4),(0, 2),(2, 4),(2, 5),(0, 6),(2, 6)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G05
