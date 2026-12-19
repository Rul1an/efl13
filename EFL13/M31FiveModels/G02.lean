module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G02
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 4),(1, 4),(2, 5),(3, 5),(4, 5),(0, 6),(1, 6),(2, 6),(3, 6),(4, 6),(5, 6)]
def rules : List Rule := [⟨{0},⟨[],[(0, 4),(1, 4),(4, 5),(2, 5),(3, 5),(0, 6),(1, 6),(2, 6),(3, 6),(4, 6),(5, 6)]⟩⟩,
⟨{1},⟨[],[(1, 4),(0, 4),(4, 5),(2, 5),(3, 5),(1, 6),(0, 6),(2, 6),(3, 6),(4, 6),(5, 6)]⟩⟩,
⟨{4},⟨[],[(0, 4),(1, 4),(4, 5),(2, 5),(3, 5),(4, 6),(0, 6),(1, 6),(2, 6),(3, 6),(5, 6)]⟩⟩,
⟨{6},⟨[(3, 5)],[(3, 6),(0, 6),(0, 4),(1, 4),(4, 5),(2, 5),(1, 6),(2, 6),(4, 6),(5, 6)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G02
