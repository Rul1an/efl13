module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData06
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case06
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 6 325 297 47 8225 10305 12417 14593 16897 20498 22594 24706 26882 29186 32788 34852 36996 39172 41476 45192 47368 49672 53296 55376 57488 59664 61968 65632 67744 69920 72224 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 297 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 297 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case06
