module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData12
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case12
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 12 344 310 47 8321 10497 12801 16394 18450 20514 22594 24706 26882 29186 32780 34836 36900 38980 41092 43268 45572 49192 51272 53384 55560 57864 61488 63568 65680 67856 70160 73888 76064 78368 82112 84288 86592
theorem accepted : matrix 310 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 310 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case12
