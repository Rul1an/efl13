module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData48
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case48
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 48 360 336 47 8201 10257 12353 14465 16641 18945 20490 22546 24610 26754 28930 31234 32780 34836 36996 39172 41476 45096 47176 49288 51464 53768 55344 57424 59536 61712 64016 65632 67744 69920 72224 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 336 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 336 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case48
