module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G41
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 4),(1, 5),(2, 6),(0, 7),(3, 7),(3, 8),(4, 8),(1, 9),(2, 9),(5, 9),(6, 9)]
def rules : List Rule := [⟨{},⟨[],[(0, 4),(1, 5),(2, 6),(0, 7),(3, 7),(3, 8),(4, 8),(1, 9),(2, 9),(5, 9),(6, 9)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G41
