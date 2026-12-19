module
public import EFL13.M31Five.Profile
@[expose] public section
namespace EFLM31FiveCases.R43
open EFLM31Five EFLM36Census EFLM34Overlap
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def records : List EFLM31Five.Order := []
theorem done : Root [12, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by apply finite_root _ records <;> decide +kernel
end EFLM31FiveCases.R43
