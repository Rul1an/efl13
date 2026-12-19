module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData29
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case29
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 29 342 311 47 8209 10273 12353 14465 16641 18945 20486 22538 24834 27138 28692 30756 32836 34948 37124 39428 43032 45096 47176 49288 51464 53768 57424 59536 61712 64016 67680 69792 71968 74272 78144 80448 84352 86656 90880
theorem accepted : matrix 311 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 311 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case29
