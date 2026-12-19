module
public meta import CrossMasks
public import EFL13.M33Three.LeafCrossJoin
public import EFL13.M33Three.CrossData56
public import EFL13.M33Three.LeafCrossQuick
@[expose] public section
namespace EFL13M33Three.Cross.Cross44Case56
set_option maxHeartbeats 0
set_option maxRecDepth 16384
crossRows 56 389 340 47 8197 10249 12305 14369 16449 18561 20737 23041 24582 26634 28690 30754 32834 34946 37122 39426 40980 43044 45124 47236 49412 51716 53272 55336 57416 59528 61704 64008 65616 67728 69904 72208 73824 75936 78112 80416 82496 86656 90880
theorem accepted : matrix 340 masks := Quick.matrix_quick (by decide +kernel)
theorem hit {x y : Nat} (m : x ∈ masks.flatten) (j : y ∈ masks.flatten) :
    Joint 340 x y := matrixSound accepted m j
end EFL13M33Three.Cross.Cross44Case56
