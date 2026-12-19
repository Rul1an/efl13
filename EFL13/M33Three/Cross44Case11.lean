module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData11
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case11
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 11 343 307 47 8225 10305 12417 14593 16897 20490 22546 25090 28684 30740 32804 34884 36996 39172 41476 45096 47176 49288 51464 53768 57392 59472 61584 63760 66064 69792 71968 74272 78016 80192 82496 86656 90880
theorem accepted : matrix 307 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 307 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case11
