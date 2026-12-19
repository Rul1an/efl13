module
public import EFL13.M31Five.Profile
public import EFL13.M31FiveModels.G02
@[expose] public section
namespace EFLM31FiveCases.R08
open EFLM31Five EFLM36Census EFLM34Overlap EFLM31FiveModels
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def model2 : Model := ⟨family G02.edges,pair_graph _ (by decide +kernel),G02.works⟩
def records : List EFLM31Five.Order := [⟨model2,[6, 4, 5, 0, 1, 2, 3, 7, 8, 9, 10, 11, 12]⟩]
theorem done : Root [6, 4, 4, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0] := by apply finite_root _ records <;> decide +kernel
end EFLM31FiveCases.R08
