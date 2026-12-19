module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G19
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 5),(1, 6),(2, 6),(3, 7),(4, 7),(0, 8),(1, 8),(2, 8),(3, 8),(4, 8),(5, 8)]
def rules : List Rule := [⟨{1},⟨[],[(0, 5),(1, 6),(2, 6),(3, 7),(4, 7),(1, 8),(0, 8),(2, 8),(3, 8),(4, 8),(5, 8)]⟩⟩,
⟨{3},⟨[],[(0, 5),(1, 6),(2, 6),(3, 7),(4, 7),(3, 8),(0, 8),(1, 8),(2, 8),(4, 8),(5, 8)]⟩⟩,
⟨{2},⟨[],[(0, 5),(1, 6),(2, 6),(3, 7),(4, 7),(2, 8),(0, 8),(1, 8),(3, 8),(4, 8),(5, 8)]⟩⟩,
⟨{4},⟨[],[(0, 5),(1, 6),(2, 6),(3, 7),(4, 7),(4, 8),(0, 8),(1, 8),(2, 8),(3, 8),(5, 8)]⟩⟩,
⟨{8},⟨[],[(0, 5),(1, 6),(2, 6),(3, 7),(4, 7),(0, 8),(1, 8),(2, 8),(3, 8),(4, 8),(5, 8)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G19
