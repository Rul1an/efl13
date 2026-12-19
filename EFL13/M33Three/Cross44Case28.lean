module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData28
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case28
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 28 357 325 47 8195 10273 12353 14465 16641 18945 20486 22538 24594 27138 30732 32788 34852 36932 39044 41220 43524 45096 47176 49288 51464 53768 57392 59472 61584 63760 66064 69792 71968 74272 78016 80192 82496 86656 90880
theorem accepted : matrix 325 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 325 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case28
