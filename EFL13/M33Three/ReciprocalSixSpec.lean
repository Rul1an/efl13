module
public import EFL13.M33Three.ReciprocalSixRows
@[expose] public section
namespace EFL13M33Three.Outside.SmallBook.Six
set_option maxHeartbeats 48000000
set_option maxRecDepth 32768
def plans : List (List ℕ × List Low) := [([193, 386, 324], [6, 5, 4, 3, 2, 1, 0]), ([193, 386, 772], [6, 5, 4, 3, 2, 0, 1]), ([193, 322, 580], [6, 5, 4, 3, 2, 1, 0]), ([193, 386, 1540], [6, 5, 4, 3, 2, 0, 1]), ([193, 770, 3076], [6, 5, 4, 3, 2, 1, 0])]
def AllPlans := ∀ p ∈ plans, Done p.1 (p.2.map (rows p.1))
theorem uniqueRows : ∀ p ∈ plans, p.2.Nodup := by decide +kernel
end EFL13M33Three.Outside.SmallBook.Six
