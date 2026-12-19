module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData30
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case30
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 30 340 317 47 8209 10273 12353 14465 16641 18945 20486 22786 25090 28684 30740 32804 34884 36996 39172 41476 43032 45096 47176 49288 51464 53768 57424 59536 61712 64016 67680 69792 71968 74272 78144 80448 84352 86656 90880
theorem accepted : matrix 317 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 317 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case30
