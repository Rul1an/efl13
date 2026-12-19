module
public import EFL13.M33Three.CycleWordPaint
@[expose] public section
namespace EFL13M33Three.SixCycles.WordOrder
open EFL13M33Stars
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private def wC6P38 : List Witness := []
theorem solveC6P38 {w : Word} (hw : w ∈ branch false [4, 4, 0]) : EFLCritical.Colorable (decoded (whole (spec false w))) 12 :=
  branch_colour (rows := wC6P38) (by decide +kernel) (by decide +kernel) hw
end EFL13M33Three.SixCycles.WordOrder
