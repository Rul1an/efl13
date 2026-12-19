module
public import EFL13.M31Five.Profile
public import EFL13.M31FiveModels.G18
public import EFL13.M31FiveModels.G20
public import EFL13.M31FiveModels.G21
public import EFL13.M31FiveModels.G22
public import EFL13.M31FiveModels.G23
public import EFL13.M31FiveModels.G24
public import EFL13.M31FiveModels.G25
public import EFL13.M31FiveModels.G26
public import EFL13.M31FiveModels.G28
public import EFL13.M31FiveModels.G29
public import EFL13.M31FiveModels.G30
public import EFL13.M31FiveModels.G31
public import EFL13.M31FiveModels.G32
public import EFL13.M31FiveModels.G33
public import EFL13.M31FiveModels.G34
public import EFL13.M31FiveModels.G35
@[expose] public section
namespace EFLM31FiveCases.R02
open EFLM31Five EFLM36Census EFLM34Overlap EFLM31FiveModels
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def model18 : Model := ⟨family G18.edges,pair_graph _ (by decide +kernel),G18.works⟩
def model20 : Model := ⟨family G20.edges,pair_graph _ (by decide +kernel),G20.works⟩
def model21 : Model := ⟨family G21.edges,pair_graph _ (by decide +kernel),G21.works⟩
def model22 : Model := ⟨family G22.edges,pair_graph _ (by decide +kernel),G22.works⟩
def model23 : Model := ⟨family G23.edges,pair_graph _ (by decide +kernel),G23.works⟩
def model24 : Model := ⟨family G24.edges,pair_graph _ (by decide +kernel),G24.works⟩
def model25 : Model := ⟨family G25.edges,pair_graph _ (by decide +kernel),G25.works⟩
def model26 : Model := ⟨family G26.edges,pair_graph _ (by decide +kernel),G26.works⟩
def model28 : Model := ⟨family G28.edges,pair_graph _ (by decide +kernel),G28.works⟩
def model29 : Model := ⟨family G29.edges,pair_graph _ (by decide +kernel),G29.works⟩
def model30 : Model := ⟨family G30.edges,pair_graph _ (by decide +kernel),G30.works⟩
def model31 : Model := ⟨family G31.edges,pair_graph _ (by decide +kernel),G31.works⟩
def model32 : Model := ⟨family G32.edges,pair_graph _ (by decide +kernel),G32.works⟩
def model33 : Model := ⟨family G33.edges,pair_graph _ (by decide +kernel),G33.works⟩
def model34 : Model := ⟨family G34.edges,pair_graph _ (by decide +kernel),G34.works⟩
def model35 : Model := ⟨family G35.edges,pair_graph _ (by decide +kernel),G35.works⟩
def records : List EFLM31Five.Order := [⟨model28,[7, 8, 3, 0, 1, 2, 4, 5, 6, 9, 10, 11, 12]⟩,⟨model29,[7, 8, 3, 1, 0, 4, 5, 2, 6, 9, 10, 11, 12]⟩,⟨model29,[7, 8, 3, 0, 4, 1, 5, 2, 6, 9, 10, 11, 12]⟩,⟨model21,[7, 8, 3, 4, 1, 2, 0, 5, 6, 9, 10, 11, 12]⟩,⟨model20,[7, 8, 3, 4, 1, 0, 5, 2, 6, 9, 10, 11, 12]⟩,⟨model20,[7, 8, 3, 4, 0, 1, 5, 2, 6, 9, 10, 11, 12]⟩,⟨model21,[8, 7, 3, 4, 0, 5, 1, 2, 6, 9, 10, 11, 12]⟩,⟨model18,[7, 8, 2, 3, 4, 1, 5, 6, 0, 9, 10, 11, 12]⟩,⟨model22,[7, 8, 1, 2, 3, 4, 0, 5, 6, 9, 10, 11, 12]⟩,⟨model33,[7, 8, 2, 3, 0, 4, 1, 5, 6, 9, 10, 11, 12]⟩,⟨model33,[7, 8, 2, 0, 3, 4, 1, 5, 6, 9, 10, 11, 12]⟩,⟨model32,[7, 8, 2, 0, 1, 4, 5, 3, 6, 9, 10, 11, 12]⟩,⟨model34,[7, 8, 2, 0, 4, 3, 1, 5, 6, 9, 10, 11, 12]⟩,⟨model34,[7, 8, 2, 0, 4, 1, 5, 3, 6, 9, 10, 11, 12]⟩,⟨model33,[7, 8, 0, 2, 3, 4, 1, 5, 6, 9, 10, 11, 12]⟩,⟨model32,[7, 8, 0, 2, 1, 4, 5, 3, 6, 9, 10, 11, 12]⟩,⟨model32,[7, 8, 0, 1, 2, 4, 5, 3, 6, 9, 10, 11, 12]⟩,⟨model33,[8, 7, 4, 1, 5, 0, 2, 3, 6, 9, 10, 11, 12]⟩,⟨model34,[7, 8, 0, 4, 2, 3, 1, 5, 6, 9, 10, 11, 12]⟩,⟨model34,[7, 8, 0, 4, 2, 1, 5, 3, 6, 9, 10, 11, 12]⟩,⟨model33,[8, 7, 1, 5, 4, 0, 2, 3, 6, 9, 10, 11, 12]⟩,⟨model26,[7, 8, 4, 0, 2, 3, 1, 5, 6, 9, 10, 11, 12]⟩,⟨model26,[7, 8, 4, 0, 2, 1, 3, 5, 6, 9, 10, 11, 12]⟩,⟨model31,[7, 8, 3, 2, 4, 1, 5, 6, 0, 9, 10, 11, 12]⟩,⟨model25,[7, 8, 4, 0, 1, 2, 3, 5, 6, 9, 10, 11, 12]⟩,⟨model30,[7, 8, 3, 2, 1, 5, 4, 6, 0, 9, 10, 11, 12]⟩,⟨model30,[7, 8, 3, 1, 2, 5, 4, 6, 0, 9, 10, 11, 12]⟩,⟨model31,[8, 7, 3, 1, 5, 2, 4, 6, 0, 9, 10, 11, 12]⟩,⟨model24,[7, 8, 3, 4, 1, 2, 5, 6, 0, 9, 10, 11, 12]⟩,⟨model35,[7, 8, 2, 3, 1, 5, 0, 4, 6, 9, 10, 11, 12]⟩,⟨model23,[7, 8, 2, 3, 4, 0, 5, 6, 1, 9, 10, 11, 12]⟩]
theorem done : Root [4, 4, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0] := by apply finite_root _ records <;> decide +kernel
end EFLM31FiveCases.R02
