module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G17
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 3),(1, 4),(0, 5),(2, 5),(0, 6),(2, 6),(3, 6),(0, 7),(1, 7),(4, 7),(6, 7)]
def rules : List Rule := [⟨{},⟨[],[(1, 4),(2, 5),(0, 5),(0, 3),(0, 6),(2, 6),(3, 6),(0, 7),(1, 7),(4, 7),(6, 7)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G17
