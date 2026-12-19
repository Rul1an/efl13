module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData42
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case42
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 42 373 321 47 8201 10273 12353 14465 16641 18945 20486 22562 24642 26754 28930 31234 32780 34836 36996 39172 41476 43032 45096 47176 49288 51464 53768 55344 57424 59536 61712 64016 67744 69920 72224 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 321 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 321 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case42
