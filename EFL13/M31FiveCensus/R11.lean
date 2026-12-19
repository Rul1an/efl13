module
public import EFL13.M31Five.Profile
public import EFL13.M31FiveModels.G01
@[expose] public section
namespace EFLM31FiveCases.R11
open EFLM31Five EFLM36Census EFLM34Overlap EFLM31FiveModels
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def model1 : Model := ⟨family G01.edges,pair_graph _ (by decide +kernel),G01.works⟩
def records : List EFLM31Five.Order := [⟨model1,[5, 6, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12]⟩]
theorem done : Root [6, 6, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0] := by apply finite_root _ records <;> decide +kernel
end EFLM31FiveCases.R11
