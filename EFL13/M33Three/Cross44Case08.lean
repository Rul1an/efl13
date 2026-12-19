module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData08
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case08
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 8 358 304 47 8201 10305 12417 14593 16897 20486 22562 24706 26882 29186 32788 34884 37124 39428 43032 45096 47368 49672 53296 55376 57488 59664 61968 65632 67744 69920 72224 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 304 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 304 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case08
