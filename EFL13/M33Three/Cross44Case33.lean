module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData33
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case33
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 33 353 326 47 8201 10257 12417 14593 16897 20490 22546 24642 26882 29186 32780 34836 36900 39172 41476 45096 47176 49288 51464 53768 55344 57424 59536 61712 64016 65632 67744 69920 72224 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 326 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 326 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case33
