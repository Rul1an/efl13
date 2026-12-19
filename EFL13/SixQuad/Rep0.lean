module
public import EFL13.SixQuad.NormaalQ
@[expose] public section

namespace EFLQ6
open Finset EFLLeeg15
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def representative0 : EFLSK.Cert := ⟨[31, 225, 1824, 3216, 4744, 5188, 6402], [(0, 10), (0, 8), (0, 9), (0, 11), (0, 12), (1, 7), (1, 5), (1, 6), (1, 9), (1, 10), (2, 5), (2, 7), (2, 8), (2, 9), (2, 11), (3, 5), (3, 6), (3, 8), (3, 10), (3, 11), (4, 5), (4, 6), (4, 8), (4, 9), (4, 12), (5, 11), (5, 12), (6, 8), (6, 9), (6, 11), (7, 8), (9, 11)]⟩

theorem representative0_star : representative0.StarCheck := by decide
end EFLQ6
