module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G00
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 2),(1, 2),(0, 3),(1, 3),(0, 4),(1, 4),(2, 4),(0, 5),(1, 5),(2, 5),(4, 5)]
def rules : List Rule := [⟨{2},⟨[(4, 5)],[(2, 4),(0, 2),(1, 2),(0, 3),(1, 3),(0, 4),(1, 4),(0, 5),(1, 5),(2, 5)]⟩⟩,
⟨{4},⟨[(2, 5)],[(2, 4),(0, 4),(0, 2),(1, 2),(0, 3),(1, 3),(1, 4),(0, 5),(1, 5),(4, 5)]⟩⟩,
⟨{5},⟨[(2, 4)],[(2, 5),(0, 5),(0, 2),(1, 2),(0, 3),(1, 3),(0, 4),(1, 4),(1, 5),(4, 5)]⟩⟩,
⟨{0},⟨[],[(0, 3),(0, 2),(1, 3),(1, 2),(0, 4),(1, 4),(2, 4),(0, 5),(1, 5),(2, 5),(4, 5)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G00
