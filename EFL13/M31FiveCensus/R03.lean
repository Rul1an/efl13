module
public import EFL13.M31Five.Profile
public import EFL13.M31FiveModels.G08
public import EFL13.M31FiveModels.G10
public import EFL13.M31FiveModels.G11
public import EFL13.M31FiveModels.G12
public import EFL13.M31FiveModels.G13
public import EFL13.M31FiveModels.G14
public import EFL13.M31FiveModels.G15
public import EFL13.M31FiveModels.G16
public import EFL13.M31FiveModels.G17
@[expose] public section
namespace EFLM31FiveCases.R03
open EFLM31Five EFLM36Census EFLM34Overlap EFLM31FiveModels
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def model8 : Model := ⟨family G08.edges,pair_graph _ (by decide +kernel),G08.works⟩
def model10 : Model := ⟨family G10.edges,pair_graph _ (by decide +kernel),G10.works⟩
def model11 : Model := ⟨family G11.edges,pair_graph _ (by decide +kernel),G11.works⟩
def model12 : Model := ⟨family G12.edges,pair_graph _ (by decide +kernel),G12.works⟩
def model13 : Model := ⟨family G13.edges,pair_graph _ (by decide +kernel),G13.works⟩
def model14 : Model := ⟨family G14.edges,pair_graph _ (by decide +kernel),G14.works⟩
def model15 : Model := ⟨family G15.edges,pair_graph _ (by decide +kernel),G15.works⟩
def model16 : Model := ⟨family G16.edges,pair_graph _ (by decide +kernel),G16.works⟩
def model17 : Model := ⟨family G17.edges,pair_graph _ (by decide +kernel),G17.works⟩
def records : List EFLM31Five.Order := [⟨model8,[6, 5, 7, 0, 1, 3, 4, 2, 8, 9, 10, 11, 12]⟩,⟨model8,[5, 7, 6, 2, 0, 1, 3, 4, 8, 9, 10, 11, 12]⟩,⟨model13,[6, 7, 5, 1, 0, 4, 2, 3, 8, 9, 10, 11, 12]⟩,⟨model11,[6, 7, 5, 1, 2, 0, 3, 4, 8, 9, 10, 11, 12]⟩,⟨model12,[5, 7, 6, 1, 2, 3, 0, 4, 8, 9, 10, 11, 12]⟩,⟨model10,[5, 7, 6, 2, 1, 0, 3, 4, 8, 9, 10, 11, 12]⟩,⟨model11,[5, 7, 6, 3, 1, 2, 4, 0, 8, 9, 10, 11, 12]⟩,⟨model13,[5, 7, 6, 2, 3, 1, 0, 4, 8, 9, 10, 11, 12]⟩,⟨model12,[7, 5, 6, 0, 4, 1, 2, 3, 8, 9, 10, 11, 12]⟩,⟨model11,[7, 6, 5, 3, 4, 1, 2, 0, 8, 9, 10, 11, 12]⟩,⟨model13,[7, 6, 5, 2, 3, 1, 0, 4, 8, 9, 10, 11, 12]⟩,⟨model11,[7, 5, 6, 3, 4, 1, 2, 0, 8, 9, 10, 11, 12]⟩,⟨model10,[7, 5, 6, 2, 3, 1, 0, 4, 8, 9, 10, 11, 12]⟩,⟨model13,[7, 5, 6, 2, 3, 1, 0, 4, 8, 9, 10, 11, 12]⟩,⟨model16,[7, 0, 6, 4, 2, 3, 5, 1, 8, 9, 10, 11, 12]⟩,⟨model16,[7, 0, 6, 2, 4, 3, 5, 1, 8, 9, 10, 11, 12]⟩,⟨model17,[7, 0, 6, 1, 4, 3, 5, 2, 8, 9, 10, 11, 12]⟩,⟨model14,[7, 4, 6, 2, 3, 0, 1, 5, 8, 9, 10, 11, 12]⟩,⟨model17,[0, 7, 6, 3, 5, 1, 4, 2, 8, 9, 10, 11, 12]⟩,⟨model16,[0, 7, 6, 3, 5, 2, 4, 1, 8, 9, 10, 11, 12]⟩,⟨model15,[6, 7, 4, 0, 2, 1, 3, 5, 8, 9, 10, 11, 12]⟩,⟨model14,[4, 7, 6, 0, 1, 2, 3, 5, 8, 9, 10, 11, 12]⟩,⟨model16,[0, 6, 7, 3, 5, 1, 2, 4, 8, 9, 10, 11, 12]⟩,⟨model17,[0, 6, 7, 3, 5, 2, 1, 4, 8, 9, 10, 11, 12]⟩,⟨model15,[6, 4, 7, 0, 2, 1, 3, 5, 8, 9, 10, 11, 12]⟩,⟨model15,[4, 6, 7, 0, 1, 2, 3, 5, 8, 9, 10, 11, 12]⟩,⟨model14,[4, 6, 7, 0, 1, 2, 3, 5, 8, 9, 10, 11, 12]⟩]
theorem done : Root [4, 4, 4, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0] := by apply finite_root _ records <;> decide +kernel
end EFLM31FiveCases.R03
