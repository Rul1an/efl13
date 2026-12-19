module
public import EFL13.M31Five.Rules
@[expose] public section
namespace EFLM31FiveModels.G04
open EFLM31Five EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def edges : List Edge := [(0, 3),(0, 4),(1, 4),(3, 4),(0, 5),(1, 5),(2, 5),(0, 6),(2, 6),(4, 6),(5, 6)]
def rules : List Rule := [⟨{1},⟨[],[(1, 4),(3, 4),(0, 3),(0, 4),(0, 5),(1, 5),(2, 5),(0, 6),(2, 6),(4, 6),(5, 6)]⟩⟩,
⟨{},⟨[(1, 5),(4, 6)],[(1, 4),(3, 4),(0, 3),(0, 4),(0, 5),(2, 5),(0, 6),(2, 6),(5, 6)]⟩⟩,
⟨{},⟨[(1, 4),(0, 5)],[(1, 5),(2, 5),(2, 6),(5, 6),(0, 6),(0, 3),(0, 4),(3, 4),(4, 6)]⟩⟩,
⟨{4},⟨[],[(1, 4),(0, 4),(0, 3),(3, 4),(0, 5),(1, 5),(2, 5),(0, 6),(2, 6),(4, 6),(5, 6)]⟩⟩,
⟨{3},⟨[],[(0, 3),(3, 4),(0, 4),(1, 4),(0, 5),(1, 5),(2, 5),(0, 6),(2, 6),(4, 6),(5, 6)]⟩⟩]
theorem works : modelWorks (family edges) := rules_sound _ rules (by decide +kernel)
end EFLM31FiveModels.G04
