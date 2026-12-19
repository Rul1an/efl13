module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData24
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case24
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 24 356 314 47 8201 10273 12353 14465 16641 18945 20498 22594 24706 26882 29186 32788 34852 36996 39172 41476 45080 47240 49416 51720 55344 57424 59536 61712 64016 65632 67744 69920 72224 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 314 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 314 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case24
