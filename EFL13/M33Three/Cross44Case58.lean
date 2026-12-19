module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData58
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case58
set_option maxHeartbeats 0
set_option maxRecDepth 16384
crossRows 58 377 343 47 8201 10257 12321 14465 16641 18945 20486 22546 24610 26754 28930 31234 32780 34836 36900 38980 41092 43268 45572 47128 49192 51272 53384 55560 57864 59472 61584 63760 66064 67680 69792 71968 74272 75968 78144 80448 84352 86656 90880
theorem accepted : matrix 343 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 343 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case58
