module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G48
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 4),(1, 5),(2, 6),(0, 7),(4, 7),(1, 8),(5, 8),(2, 9),(3, 9),(3, 10),(6, 10)]
def rules : List Rule := [⟨{},⟨[],[(0, 4),(1, 5),(2, 6),(0, 7),(4, 7),(1, 8),(5, 8),(2, 9),(3, 9),(3, 10),(6, 10)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G48
