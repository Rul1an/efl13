module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData19
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case19
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 19 334 313 47 8209 10273 12353 14465 16641 18945 20486 22538 24642 26754 28930 31234 32788 34852 37124 39428 43032 45096 47176 49288 51464 53768 57424 59536 61712 64016 67680 69792 71968 74272 78144 80448 84352 86656 90880
theorem accepted : matrix 313 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 313 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case19
