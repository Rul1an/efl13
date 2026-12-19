module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData57
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case57
set_option maxHeartbeats 0
set_option maxRecDepth 16384
crossRows 57 391 346 47 8197 10249 12305 14369 16641 18945 20486 22538 24594 26658 28738 30850 33026 35330 36884 38948 41028 43140 45316 47620 49176 51240 53320 55432 57608 59912 61520 63632 65808 68112 69728 71840 74016 76320 78144 80448 84352 86656 90880
theorem accepted : matrix 346 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 346 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case57
