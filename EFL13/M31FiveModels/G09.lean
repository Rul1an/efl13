module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G09
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 4),(1, 5),(0, 6),(2, 6),(3, 6),(1, 7),(2, 7),(3, 7),(4, 7),(5, 7),(6, 7)]
def rules : List Rule := [⟨{},⟨[],[(0, 4),(1, 5),(0, 6),(2, 6),(3, 6),(6, 7),(1, 7),(2, 7),(3, 7),(4, 7),(5, 7)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G09
