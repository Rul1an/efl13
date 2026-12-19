module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData00
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case00
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 0 350 305 47 8225 10305 12417 14593 16897 20490 22546 24706 26882 29186 32780 34836 36900 38980 41092 43268 45572 49192 51272 53384 55560 57864 61488 63568 65680 67856 70160 73888 76064 78368 82112 84288 86592
theorem accepted : matrix 305 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 305 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case00
