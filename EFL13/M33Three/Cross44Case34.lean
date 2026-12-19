module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData34
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case34
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 34 345 317 47 8201 10305 12417 14593 16897 20490 22562 24706 26882 29186 32788 34948 37124 39428 40984 43048 45128 47240 49416 51720 53296 55376 57488 59664 61968 65632 67744 69920 72224 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 317 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 317 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case34
