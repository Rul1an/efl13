module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData03
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case03
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 3 327 303 47 8225 10305 12417 14593 16897 20498 22594 24706 26882 29186 32780 34884 36996 39172 41476 45096 47240 49416 51720 55344 57488 59664 61968 65632 67744 69920 72224 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 303 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 303 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case03
