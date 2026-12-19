module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData13
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case13
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 13 336 297 47 8705 12298 14354 16418 18498 20610 22786 25090 28684 30740 32804 34884 36996 39172 41476 45096 47176 49288 51464 53768 57392 59472 61584 63760 66064 69792 71968 74272 78016 80192 82496 86656 90880
theorem accepted : matrix 297 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 297 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case13
