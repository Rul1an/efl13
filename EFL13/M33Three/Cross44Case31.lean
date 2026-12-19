module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData31
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case31
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 31 369 320 47 8195 10245 12417 14593 16897 20490 22546 24610 26690 28802 30978 33282 34828 36884 38948 41028 43140 45316 47620 49192 51272 53384 55560 57864 61488 63568 65680 67856 70160 73888 76064 78368 82112 84288 86592
theorem accepted : matrix 320 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 320 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case31
