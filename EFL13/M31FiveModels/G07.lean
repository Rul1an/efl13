module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G07
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 5),(1, 5),(2, 6),(3, 6),(4, 6),(0, 7),(1, 7),(2, 7),(3, 7),(4, 7),(6, 7)]
def rules : List Rule := [⟨{2},⟨[],[(0, 5),(1, 5),(2, 6),(3, 6),(4, 6),(2, 7),(0, 7),(1, 7),(3, 7),(4, 7),(6, 7)]⟩⟩,
⟨{0},⟨[],[(0, 5),(1, 5),(0, 7),(1, 7),(2, 7),(2, 6),(3, 6),(4, 6),(3, 7),(4, 7),(6, 7)]⟩⟩,
⟨{1},⟨[],[(0, 5),(1, 5),(1, 7),(0, 7),(2, 7),(2, 6),(3, 6),(4, 6),(3, 7),(4, 7),(6, 7)]⟩⟩,
⟨{3},⟨[],[(0, 5),(1, 5),(3, 6),(2, 6),(4, 6),(3, 7),(0, 7),(1, 7),(2, 7),(4, 7),(6, 7)]⟩⟩,
⟨{7},⟨[],[(0, 5),(1, 5),(0, 7),(1, 7),(2, 7),(2, 6),(3, 6),(4, 6),(3, 7),(4, 7),(6, 7)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G07
