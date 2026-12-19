module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData51
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case51
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 51 368 324 47 8195 10257 12353 14465 16641 18945 20490 22562 24706 26882 29186 30732 32788 34948 37124 39428 43032 45096 47176 49288 51464 53768 55344 57424 59536 61712 64016 65632 67744 69920 72224 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 324 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 324 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case51
