module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData54
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case54
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 54 373 342 47 8195 10245 12297 14353 16897 20490 22546 24610 26690 28802 30978 33282 34828 36884 38948 41028 43140 45316 47620 49192 51272 53384 55560 57864 59440 61520 63632 65808 68112 69792 71968 74272 78016 80192 82496 86656 90880
theorem accepted : matrix 342 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 342 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case54
