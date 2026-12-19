module
public import EFL13.M33Three.CycleWordPaint
@[expose] public section
namespace EFL13M33Three.SixCycles.WordOrder
open EFL13M33Stars
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private def wC6P01 : List Witness := []
theorem solveC6P01 {w : Word} (hw : w ∈ branch false [0, 0, 1]) : EFLCritical.Colorable (decoded (whole (spec false w))) 12 :=
  branch_colour (rows := wC6P01) (by decide +kernel) (by decide +kernel) hw
end EFL13M33Three.SixCycles.WordOrder
