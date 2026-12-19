module
public import EFL13.M33Three.CycleWordPaint
@[expose] public section
namespace EFL13M33Three.SixCycles.WordOrder
open EFL13M33Stars
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private def wC6P24 : List Witness := []
theorem solveC6P24 {w : Word} (hw : w ∈ branch false [3, 3, 4]) : EFLCritical.Colorable (decoded (whole (spec false w))) 12 :=
  branch_colour (rows := wC6P24) (by decide +kernel) (by decide +kernel) hw
end EFL13M33Three.SixCycles.WordOrder
