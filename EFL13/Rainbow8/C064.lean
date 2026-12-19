module
public import EFL13.Rainbow8.Columns
@[expose] public section
namespace EFLRainbow8
set_option maxRecDepth 16384
set_option maxHeartbeats 0
theorem hit64 : cover 3 tail65 (col0 &&& col64) = true := by decide +kernel
end EFLRainbow8
