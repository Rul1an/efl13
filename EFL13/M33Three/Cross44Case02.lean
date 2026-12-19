module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData02
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case02
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 2 332 304 47 8225 10305 12417 14593 16897 20498 22594 24706 26882 29186 32780 34884 36996 39172 41476 45080 47144 49416 51720 55344 57424 59536 61712 64016 67680 69792 71968 74272 78144 80448 84352 86656 90880
theorem accepted : matrix 304 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 304 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case02
