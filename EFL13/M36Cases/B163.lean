module
public import EFL13.M36.Plan
@[expose] public section
namespace EFLM36Cases.B163
open EFLM36Star EFL13Geometry EFLM34Overlap
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
def p1313 : Plan := ⟨[(0, 5), (1, 6), (2, 7), (3, 8), (0, 9), (5, 9), (1, 10), (6, 10), (2, 11), (3, 11), (4, 11), (4, 12), (7, 12), (8, 12), (11, 12)],[],[11, 12, 0, 1, 2, 3, 5, 6]⟩
def p1314 : Plan := ⟨[(0, 5), (1, 6), (2, 7), (3, 8), (0, 9), (5, 9), (1, 10), (4, 10), (2, 11), (4, 11), (7, 11), (3, 12), (6, 12), (8, 12), (11, 12)],[],[11, 12, 0, 1, 2, 3, 4, 5]⟩
def p1315 : Plan := ⟨[(0, 5), (1, 6), (2, 7), (3, 8), (0, 9), (5, 9), (1, 10), (4, 10), (2, 11), (3, 11), (7, 11), (4, 12), (6, 12), (8, 12), (11, 12)],[],[11, 12, 0, 1, 2, 3, 4, 5]⟩
def p1316 : Plan := ⟨[(0, 5), (1, 6), (2, 7), (3, 8), (0, 9), (5, 9), (1, 10), (4, 10), (2, 11), (3, 11), (4, 11), (6, 12), (7, 12), (8, 12), (11, 12)],[],[11, 12, 0, 1, 2, 3, 4, 5]⟩
def p1317 : Plan := ⟨[(0, 5), (1, 6), (2, 7), (3, 8), (0, 9), (4, 9), (4, 10), (5, 10), (1, 11), (2, 11), (6, 11), (3, 12), (7, 12), (8, 12), (11, 12)],[],[11, 12, 0, 4, 1, 2, 3, 5]⟩
def p1318 : Plan := ⟨[(0, 5), (1, 6), (2, 7), (3, 8), (0, 9), (4, 9), (4, 10), (5, 10), (1, 11), (2, 11), (3, 11), (6, 12), (7, 12), (8, 12), (11, 12)],[],[11, 12, 0, 4, 1, 2, 3, 5]⟩
def plans : List Plan := [p1313,p1314,p1315,p1316,p1317,p1318]
theorem valid : plans.all Plan.ok = true := by decide +kernel
theorem color {Q : Family} (g : EFLLeeg15.Lineair Q) (rk : ∀ L ∈ Q, L.card ≤ 3) (few : (EFL13M32Pairs.T Q).card ≤ 21) (p : Plan) (m : p ∈ plans) (eq : EFL13M32Pairs.P Q = family p.edges) : EFL13Completion.Colorable Q := p.sound g rk few eq (List.all_eq_true.mp valid p m)
end EFLM36Cases.B163
