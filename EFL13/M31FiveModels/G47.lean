module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G47
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 5),(0, 6),(5, 6),(1, 7),(2, 7),(1, 8),(3, 8),(2, 9),(4, 9),(3, 10),(4, 10)]
def rules : List Rule := [⟨{},⟨[],[(0, 5),(0, 6),(5, 6),(1, 7),(2, 7),(1, 8),(3, 8),(2, 9),(4, 9),(3, 10),(4, 10)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G47
