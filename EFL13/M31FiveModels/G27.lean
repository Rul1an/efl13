module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G27
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 4),(1, 5),(2, 6),(0, 7),(3, 7),(1, 8),(2, 8),(3, 8),(4, 8),(5, 8),(6, 8)]
def rules : List Rule := [⟨{3},⟨[],[(0, 4),(1, 5),(2, 6),(0, 7),(3, 7),(3, 8),(1, 8),(2, 8),(4, 8),(5, 8),(6, 8)]⟩⟩,
⟨{4},⟨[],[(0, 4),(1, 5),(2, 6),(0, 7),(3, 7),(4, 8),(1, 8),(2, 8),(3, 8),(5, 8),(6, 8)]⟩⟩,
⟨{1},⟨[],[(0, 4),(1, 5),(2, 6),(0, 7),(3, 7),(1, 8),(2, 8),(3, 8),(4, 8),(5, 8),(6, 8)]⟩⟩,
⟨{5},⟨[],[(0, 4),(1, 5),(2, 6),(0, 7),(3, 7),(5, 8),(1, 8),(2, 8),(3, 8),(4, 8),(6, 8)]⟩⟩,
⟨{8},⟨[],[(0, 4),(1, 5),(2, 6),(0, 7),(3, 7),(1, 8),(2, 8),(3, 8),(4, 8),(5, 8),(6, 8)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G27
