module
public import EFL13.M31Five.Profile
public import EFL13.M31FiveModels.G19
public import EFL13.M31FiveModels.G27
@[expose] public section
namespace EFLM31FiveCases.R06
open EFLM31Five EFLM36Census EFLM34Overlap EFLM31FiveModels
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def model19 : Model := ⟨family G19.edges,pair_graph _ (by decide +kernel),G19.works⟩
def model27 : Model := ⟨family G27.edges,pair_graph _ (by decide +kernel),G27.works⟩
def records : List EFLM31Five.Order := [⟨model19,[8, 1, 3, 4, 2, 0, 5, 6, 7, 9, 10, 11, 12]⟩,⟨model19,[8, 1, 3, 4, 0, 5, 2, 6, 7, 9, 10, 11, 12]⟩,⟨model19,[8, 1, 3, 2, 4, 0, 5, 6, 7, 9, 10, 11, 12]⟩,⟨model19,[8, 1, 3, 2, 0, 5, 4, 6, 7, 9, 10, 11, 12]⟩,⟨model19,[8, 1, 3, 0, 5, 4, 2, 6, 7, 9, 10, 11, 12]⟩,⟨model19,[8, 1, 3, 0, 5, 2, 4, 6, 7, 9, 10, 11, 12]⟩,⟨model27,[8, 3, 4, 1, 5, 2, 6, 7, 0, 9, 10, 11, 12]⟩,⟨model19,[8, 1, 2, 3, 4, 0, 5, 6, 7, 9, 10, 11, 12]⟩,⟨model19,[8, 1, 2, 3, 0, 5, 4, 6, 7, 9, 10, 11, 12]⟩,⟨model19,[8, 1, 2, 0, 5, 3, 4, 6, 7, 9, 10, 11, 12]⟩,⟨model19,[8, 1, 0, 5, 3, 4, 2, 6, 7, 9, 10, 11, 12]⟩,⟨model19,[8, 1, 0, 5, 3, 2, 4, 6, 7, 9, 10, 11, 12]⟩,⟨model27,[8, 3, 1, 5, 4, 2, 6, 7, 0, 9, 10, 11, 12]⟩,⟨model19,[8, 1, 0, 5, 2, 3, 4, 6, 7, 9, 10, 11, 12]⟩,⟨model27,[8, 3, 1, 5, 2, 6, 4, 7, 0, 9, 10, 11, 12]⟩,⟨model19,[8, 0, 5, 1, 3, 4, 2, 6, 7, 9, 10, 11, 12]⟩,⟨model19,[8, 0, 5, 1, 3, 2, 4, 6, 7, 9, 10, 11, 12]⟩,⟨model27,[8, 1, 5, 3, 4, 2, 6, 7, 0, 9, 10, 11, 12]⟩,⟨model19,[8, 0, 5, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12]⟩,⟨model27,[8, 1, 5, 3, 2, 6, 4, 7, 0, 9, 10, 11, 12]⟩,⟨model27,[8, 1, 5, 2, 6, 3, 4, 7, 0, 9, 10, 11, 12]⟩]
theorem done : Root [6, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0] := by apply finite_root _ records <;> decide +kernel
end EFLM31FiveCases.R06
