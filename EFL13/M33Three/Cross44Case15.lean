module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData15
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case15
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 15 346 318 47 8209 10273 12353 14465 16641 18945 20486 22538 24642 26754 28930 31234 32788 34852 36932 39044 41220 43524 47128 49192 51272 53384 55560 57864 61520 63632 65808 68112 71776 73888 76064 78368 82496 86656 90880
theorem accepted : matrix 318 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 318 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case15
