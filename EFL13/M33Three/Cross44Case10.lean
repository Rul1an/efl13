module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData10
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case10
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 10 356 313 47 8195 10305 12417 14593 16897 20486 22538 24594 26658 30740 32804 34884 36996 39172 41476 45080 47144 49224 51336 53512 55816 59472 61584 63760 66064 69728 71840 74016 76320 80192 82496 86400 88704
theorem accepted : matrix 313 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 313 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case10
