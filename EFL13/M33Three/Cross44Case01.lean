module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData01
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case01
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 1 348 315 47 8225 10305 12417 14593 16897 20498 22594 24706 26882 29186 32780 34884 36996 39172 41476 45080 47144 49224 51336 53512 55816 59440 61520 63632 65808 68112 71776 73888 76064 78368 82496 86656 90880
theorem accepted : matrix 315 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 315 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case01
