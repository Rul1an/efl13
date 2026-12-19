module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData22
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case22
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 22 349 319 47 8209 10273 12353 14465 16641 18945 20486 22594 24706 26882 29186 32780 34836 36900 38980 41092 43268 45572 47128 49192 51272 53384 55560 57864 61520 63632 65808 68112 71776 73888 76064 78368 82496 86656 90880
theorem accepted : matrix 319 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 319 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case22
