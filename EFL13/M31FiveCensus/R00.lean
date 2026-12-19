module
public import EFL13.M31Five.Profile
public import EFL13.M31FiveModels.G43
public import EFL13.M31FiveModels.G44
public import EFL13.M31FiveModels.G45
public import EFL13.M31FiveModels.G46
public import EFL13.M31FiveModels.G47
public import EFL13.M31FiveModels.G48
@[expose] public section
namespace EFLM31FiveCases.R00
open EFLM31Five EFLM36Census EFLM34Overlap EFLM31FiveModels
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def model43 : Model := ⟨family G43.edges,pair_graph _ (by decide +kernel),G43.works⟩
def model44 : Model := ⟨family G44.edges,pair_graph _ (by decide +kernel),G44.works⟩
def model45 : Model := ⟨family G45.edges,pair_graph _ (by decide +kernel),G45.works⟩
def model46 : Model := ⟨family G46.edges,pair_graph _ (by decide +kernel),G46.works⟩
def model47 : Model := ⟨family G47.edges,pair_graph _ (by decide +kernel),G47.works⟩
def model48 : Model := ⟨family G48.edges,pair_graph _ (by decide +kernel),G48.works⟩
def records : List EFLM31Five.Order := [⟨model43,[0, 5, 6, 10, 1, 4, 7, 9, 2, 3, 8, 11, 12]⟩,⟨model47,[1, 7, 8, 2, 3, 9, 10, 4, 0, 5, 6, 11, 12]⟩,⟨model45,[0, 5, 8, 10, 3, 4, 9, 1, 6, 7, 2, 11, 12]⟩,⟨model44,[2, 8, 9, 3, 4, 10, 0, 5, 6, 7, 1, 11, 12]⟩,⟨model44,[0, 5, 6, 7, 1, 2, 8, 9, 3, 4, 10, 11, 12]⟩,⟨model48,[2, 6, 9, 10, 3, 0, 4, 7, 1, 5, 8, 11, 12]⟩,⟨model45,[1, 6, 7, 2, 0, 5, 8, 10, 3, 4, 9, 11, 12]⟩,⟨model46,[1, 7, 8, 2, 3, 9, 10, 4, 0, 5, 6, 11, 12]⟩,⟨model46,[1, 7, 8, 2, 0, 5, 6, 3, 9, 10, 4, 11, 12]⟩,⟨model47,[0, 5, 6, 1, 7, 8, 2, 3, 9, 10, 4, 11, 12]⟩,⟨model48,[0, 4, 7, 2, 6, 9, 10, 3, 1, 5, 8, 11, 12]⟩,⟨model46,[0, 5, 6, 1, 7, 8, 2, 3, 9, 10, 4, 11, 12]⟩,⟨model48,[0, 4, 7, 1, 5, 8, 2, 6, 9, 10, 3, 11, 12]⟩]
theorem done : Root [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0] := by apply finite_root _ records <;> decide +kernel
end EFLM31FiveCases.R00
