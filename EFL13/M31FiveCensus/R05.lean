module
public import EFL13.M31Five.Profile
public import EFL13.M31FiveModels.G00
@[expose] public section
namespace EFLM31FiveCases.R05
open EFLM31Five EFLM36Census EFLM34Overlap EFLM31FiveModels
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def model0 : Model := ⟨family G00.edges,pair_graph _ (by decide +kernel),G00.works⟩
def records : List EFLM31Five.Order := [⟨model0,[0, 2, 4, 5, 1, 3, 6, 7, 8, 9, 10, 11, 12]⟩,⟨model0,[2, 0, 4, 5, 1, 3, 6, 7, 8, 9, 10, 11, 12]⟩,⟨model0,[2, 4, 0, 5, 1, 3, 6, 7, 8, 9, 10, 11, 12]⟩,⟨model0,[2, 4, 5, 0, 1, 3, 6, 7, 8, 9, 10, 11, 12]⟩]
theorem done : Root [4, 4, 4, 4, 4, 2, 0, 0, 0, 0, 0, 0, 0] := by apply finite_root _ records <;> decide +kernel
end EFLM31FiveCases.R05
