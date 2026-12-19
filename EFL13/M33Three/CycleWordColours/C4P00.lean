module
public import EFL13.M33Three.CycleWordPaint
@[expose] public section
namespace EFL13M33Three.SixCycles.WordOrder
open EFL13M33Stars
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private def wC4P00 : List Witness := []
theorem solveC4P00 {w : Word} (hw : w ∈ branch true [0, 4, 0, 4, 0]) : EFLCritical.Colorable (decoded (whole (spec true w))) 12 :=
  branch_colour (rows := wC4P00) (by decide +kernel) (by decide +kernel) hw
end EFL13M33Three.SixCycles.WordOrder
