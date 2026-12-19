module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G35
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 4),(1, 5),(0, 6),(4, 6),(1, 7),(2, 7),(3, 7),(2, 8),(3, 8),(5, 8),(7, 8)]
def rules : List Rule := [⟨{},⟨[],[(0, 4),(1, 5),(0, 6),(4, 6),(1, 7),(2, 7),(3, 7),(2, 8),(3, 8),(5, 8),(7, 8)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G35
