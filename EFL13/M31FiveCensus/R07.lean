module
public import EFL13.M31Five.Profile
public import EFL13.M31FiveModels.G06
public import EFL13.M31FiveModels.G07
public import EFL13.M31FiveModels.G09
@[expose] public section
namespace EFLM31FiveCases.R07
open EFLM31Five EFLM36Census EFLM34Overlap EFLM31FiveModels
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def model6 : Model := ⟨family G06.edges,pair_graph _ (by decide +kernel),G06.works⟩
def model7 : Model := ⟨family G07.edges,pair_graph _ (by decide +kernel),G07.works⟩
def model9 : Model := ⟨family G09.edges,pair_graph _ (by decide +kernel),G09.works⟩
def records : List EFLM31Five.Order := [⟨model6,[7, 6, 1, 2, 3, 4, 0, 5, 8, 9, 10, 11, 12]⟩,⟨model9,[7, 6, 2, 3, 4, 1, 5, 0, 8, 9, 10, 11, 12]⟩,⟨model9,[7, 6, 2, 3, 1, 5, 4, 0, 8, 9, 10, 11, 12]⟩,⟨model7,[7, 6, 2, 3, 4, 0, 1, 5, 8, 9, 10, 11, 12]⟩]
theorem done : Root [6, 4, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0] := by apply finite_root _ records <;> decide +kernel
end EFLM31FiveCases.R07
