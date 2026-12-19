module
public import EFL13.M33Three.TenQuartet33R03P28.Strips
public import EFL13.M33Three.QuartetOrbit

@[expose] public section
namespace EFL13M33Three.TenQuartet33R03P28
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed Triangle.Packed.Lanes
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open Triangle.Packed.Least
def ops : List Action := [⟨3582859661230608,#[0, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 14, 15, 12, 13, 17, 16, 21, 22, 23, 18, 19, 20]⟩,
⟨2722152257434128,#[0, 4, 3, 2, 1, 8, 7, 6, 5, 11, 10, 9, 12, 13, 14, 15, 16, 17, 20, 19, 18, 23, 22, 21]⟩,
⟨3582863687762448,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 12, 13, 17, 16, 18, 19, 20, 21, 22, 23]⟩,
⟨2722148230902288,#[0, 8, 7, 6, 5, 4, 3, 2, 1, 11, 10, 9, 12, 13, 14, 15, 16, 17, 23, 22, 21, 20, 19, 18]⟩,
⟨3582863687823888,#[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 16, 18, 19, 20, 21, 22, 23]⟩]
private def opsTestLocal : Action → Bool := (checked core xs)
private theorem opsAppendLocal {a b : List (Action)} (x : a.all opsTestLocal = true) (y : b.all opsTestLocal = true) :
    (a ++ b).all opsTestLocal = true := by rw [List.all_append,x,y]; rfl
private theorem opsBlockLocal0 : ((ops.drop 0).take 1).all opsTestLocal = true := by decide +kernel
private theorem opsBlockLocal1 : ((ops.drop 1).take 1).all opsTestLocal = true := by decide +kernel
private theorem opsBlockLocal2 : ((ops.drop 2).take 1).all opsTestLocal = true := by decide +kernel
private theorem opsBlockLocal3 : ((ops.drop 3).take 1).all opsTestLocal = true := by decide +kernel
private theorem opsBlockLocal4 : ((ops.drop 4).take 1).all opsTestLocal = true := by decide +kernel
theorem ops_ok : ops.all (checked core xs)=true := (opsAppendLocal (opsAppendLocal opsBlockLocal0 opsBlockLocal1) (opsAppendLocal opsBlockLocal2 (opsAppendLocal opsBlockLocal3 opsBlockLocal4)))
theorem corrupt : checked core xs ⟨3582859661230608,#[24, 5, 6, 7, 8, 1, 2, 3, 4, 9, 10, 11, 14, 15, 12, 13, 17, 16, 21, 22, 23, 18, 19, 20]⟩=false := by decide +kernel
end EFL13M33Three.TenQuartet33R03P28
