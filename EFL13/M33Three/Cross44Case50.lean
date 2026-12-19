module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData50
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case50
set_option maxHeartbeats 0
set_option maxRecDepth 8192
crossRows 50 366 327 47 8195 10249 12353 14465 16641 18945 20486 22546 24610 26882 29186 30732 32788 34852 36932 39044 41220 43524 45080 47144 49224 51336 53512 55816 57424 59536 61712 64016 67680 69792 71968 74272 78144 80448 84352 86656 90880
theorem accepted : matrix 327 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 327 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case50
