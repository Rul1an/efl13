module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData27
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case27
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 27 335 311 47 8209 10273 12353 14465 16641 18945 20514 22594 24706 26882 29186 32780 34948 37124 39428 40984 43048 45128 47240 49416 51720 55344 57424 59536 61712 64016 67744 69920 72224 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 311 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 311 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case27
