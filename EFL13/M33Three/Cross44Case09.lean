module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData09
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case09
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 9 332 301 47 8225 10305 12417 14593 16897 20498 22594 24706 26882 29186 32780 35076 37380 40984 43048 45128 47240 49416 51720 55344 57424 59536 61712 64016 67680 69792 71968 74272 78144 80448 84352 86656 90880
theorem accepted : matrix 301 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 301 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case09
