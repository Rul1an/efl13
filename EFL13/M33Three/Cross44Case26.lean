module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData26
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case26
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 26 343 321 47 8197 10273 12353 14465 16641 18945 20490 22594 24706 26882 29186 32780 34836 37124 39428 43032 45096 47176 49288 51464 53768 55344 57424 59536 61712 64016 67680 69792 71968 74272 78144 80448 84352 86656 90880
theorem accepted : matrix 321 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 321 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case26
