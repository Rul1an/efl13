module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData14
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case14
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 14 367 326 47 8209 10273 12353 14465 16641 18945 20486 22538 24594 26658 28738 30850 33026 35330 36884 38948 41028 43140 45316 47620 51224 53288 55368 57480 59656 61960 65680 67856 70160 73888 76064 78368 82112 84288 86592
theorem accepted : matrix 326 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 326 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case14
