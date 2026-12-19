module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData52
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case52
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 52 367 329 47 8201 10257 12353 14465 16641 18945 20486 22538 24594 26882 29186 32780 34836 36900 38980 41092 43268 45572 47144 49224 51336 53512 55816 57392 59472 61584 63760 66064 67680 69792 71968 74272 78144 80448 84352 86656 90880
theorem accepted : matrix 329 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 329 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case52
