module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData40
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case40
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 40 372 323 47 8197 10249 12353 14465 16641 18945 20486 22538 24594 26658 28738 30850 33026 35330 36884 38948 41028 43140 45316 47620 49176 51240 53320 55432 57608 59912 61520 63632 65808 68112 71776 73888 76064 78368 82496 86656 90880
theorem accepted : matrix 323 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 323 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case40
