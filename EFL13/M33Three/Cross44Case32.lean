module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData32
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case32
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 32 348 320 47 8197 10249 12417 14593 16897 20486 22538 24610 26690 29186 32788 34852 36932 39044 41220 43524 45080 47144 49224 51336 53512 55816 57392 59472 61584 63760 66064 69792 71968 74272 78016 80192 82496 86656 90880
theorem accepted : matrix 320 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 320 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case32
