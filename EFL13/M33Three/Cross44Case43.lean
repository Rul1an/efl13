module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData43
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case43
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 43 361 322 47 8201 10273 12353 14465 16641 18945 20486 22562 24642 26754 28930 31234 32788 34884 36996 39172 41476 43032 45128 47240 49416 51720 53296 55376 57488 59664 61968 65632 67744 69920 72224 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 322 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 322 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case43
