module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G40
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 5),(0, 6),(5, 6),(1, 7),(2, 7),(3, 8),(4, 8),(1, 9),(2, 9),(3, 9),(4, 9)]
def rules : List Rule := [⟨{},⟨[],[(0, 5),(0, 6),(5, 6),(1, 7),(2, 7),(3, 8),(4, 8),(1, 9),(2, 9),(3, 9),(4, 9)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G40
