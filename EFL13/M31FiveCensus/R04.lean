module
public import EFL13.M31Five.Profile
public import EFL13.M31FiveModels.G03
public import EFL13.M31FiveModels.G04
public import EFL13.M31FiveModels.G05
@[expose] public section
namespace EFLM31FiveCases.R04
open EFLM31Five EFLM36Census EFLM34Overlap EFLM31FiveModels
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def model3 : Model := ⟨family G03.edges,pair_graph _ (by decide +kernel),G03.works⟩
def model4 : Model := ⟨family G04.edges,pair_graph _ (by decide +kernel),G04.works⟩
def model5 : Model := ⟨family G05.edges,pair_graph _ (by decide +kernel),G05.works⟩
def records : List EFLM31Five.Order := [⟨model3,[4, 0, 6, 5, 1, 2, 3, 7, 8, 9, 10, 11, 12]⟩,⟨model4,[4, 6, 0, 5, 3, 1, 2, 7, 8, 9, 10, 11, 12]⟩,⟨model4,[4, 0, 6, 5, 3, 1, 2, 7, 8, 9, 10, 11, 12]⟩,⟨model4,[0, 5, 6, 4, 3, 2, 1, 7, 8, 9, 10, 11, 12]⟩,⟨model3,[0, 4, 6, 5, 3, 1, 2, 7, 8, 9, 10, 11, 12]⟩,⟨model4,[0, 4, 6, 5, 3, 1, 2, 7, 8, 9, 10, 11, 12]⟩,⟨model4,[0, 6, 5, 4, 3, 2, 1, 7, 8, 9, 10, 11, 12]⟩,⟨model4,[0, 6, 4, 5, 3, 2, 1, 7, 8, 9, 10, 11, 12]⟩,⟨model5,[5, 6, 0, 2, 1, 3, 4, 7, 8, 9, 10, 11, 12]⟩,⟨model5,[5, 0, 6, 2, 1, 4, 3, 7, 8, 9, 10, 11, 12]⟩,⟨model5,[0, 5, 6, 2, 4, 1, 3, 7, 8, 9, 10, 11, 12]⟩,⟨model5,[5, 0, 2, 6, 1, 4, 3, 7, 8, 9, 10, 11, 12]⟩,⟨model5,[0, 5, 2, 6, 4, 1, 3, 7, 8, 9, 10, 11, 12]⟩,⟨model3,[0, 6, 4, 5, 3, 1, 2, 7, 8, 9, 10, 11, 12]⟩,⟨model5,[0, 2, 5, 6, 4, 1, 3, 7, 8, 9, 10, 11, 12]⟩]
theorem done : Root [4, 4, 4, 4, 2, 2, 2, 0, 0, 0, 0, 0, 0] := by apply finite_root _ records <;> decide +kernel
end EFLM31FiveCases.R04
