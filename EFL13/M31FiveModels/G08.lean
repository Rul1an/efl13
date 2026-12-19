module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G08
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 5),(1, 5),(2, 5),(0, 6),(1, 6),(3, 6),(4, 6),(2, 7),(3, 7),(4, 7),(5, 7)]
def rules : List Rule := [⟨{0},⟨[],[(0, 5),(1, 5),(2, 5),(0, 6),(1, 6),(3, 6),(4, 6),(2, 7),(3, 7),(4, 7),(5, 7)]⟩⟩,
⟨{},⟨[(0, 6),(5, 7)],[(0, 5),(1, 5),(2, 5),(1, 6),(3, 6),(4, 6),(2, 7),(3, 7),(4, 7)]⟩⟩,
⟨{5},⟨[],[(0, 5),(1, 5),(2, 5),(0, 6),(1, 6),(3, 6),(4, 6),(2, 7),(3, 7),(4, 7),(5, 7)]⟩⟩,
⟨{6},⟨[],[(0, 6),(0, 5),(1, 5),(2, 5),(1, 6),(3, 6),(4, 6),(2, 7),(3, 7),(4, 7),(5, 7)]⟩⟩,
⟨{},⟨[(2, 5),(0, 6)],[(0, 5),(1, 5),(1, 6),(3, 6),(4, 6),(3, 7),(2, 7),(4, 7),(5, 7)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G08
