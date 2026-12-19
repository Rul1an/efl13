module
public import EFL13.M31Five.Profile
public import EFL13.M31FiveModels.G36
public import EFL13.M31FiveModels.G37
public import EFL13.M31FiveModels.G38
public import EFL13.M31FiveModels.G39
public import EFL13.M31FiveModels.G40
public import EFL13.M31FiveModels.G41
public import EFL13.M31FiveModels.G42
@[expose] public section
namespace EFLM31FiveCases.R01
open EFLM31Five EFLM36Census EFLM34Overlap EFLM31FiveModels
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def model36 : Model := ⟨family G36.edges,pair_graph _ (by decide +kernel),G36.works⟩
def model37 : Model := ⟨family G37.edges,pair_graph _ (by decide +kernel),G37.works⟩
def model38 : Model := ⟨family G38.edges,pair_graph _ (by decide +kernel),G38.works⟩
def model39 : Model := ⟨family G39.edges,pair_graph _ (by decide +kernel),G39.works⟩
def model40 : Model := ⟨family G40.edges,pair_graph _ (by decide +kernel),G40.works⟩
def model41 : Model := ⟨family G41.edges,pair_graph _ (by decide +kernel),G41.works⟩
def model42 : Model := ⟨family G42.edges,pair_graph _ (by decide +kernel),G42.works⟩
def records : List EFLM31Five.Order := [⟨model38,[9, 2, 3, 4, 5, 6, 7, 8, 0, 1, 10, 11, 12]⟩,⟨model38,[9, 2, 4, 3, 5, 6, 8, 7, 0, 1, 10, 11, 12]⟩,⟨model38,[9, 2, 4, 5, 3, 6, 8, 0, 7, 1, 10, 11, 12]⟩,⟨model38,[9, 4, 2, 3, 5, 8, 6, 7, 0, 1, 10, 11, 12]⟩,⟨model38,[9, 4, 2, 5, 3, 8, 6, 0, 7, 1, 10, 11, 12]⟩,⟨model38,[9, 4, 5, 2, 3, 8, 0, 6, 7, 1, 10, 11, 12]⟩,⟨model36,[9, 2, 5, 3, 4, 7, 0, 8, 1, 6, 10, 11, 12]⟩,⟨model36,[9, 2, 3, 5, 4, 7, 8, 0, 1, 6, 10, 11, 12]⟩,⟨model36,[9, 3, 2, 5, 4, 8, 7, 0, 1, 6, 10, 11, 12]⟩,⟨model36,[9, 2, 3, 4, 5, 7, 8, 0, 1, 6, 10, 11, 12]⟩,⟨model40,[9, 1, 3, 4, 2, 7, 8, 0, 5, 6, 10, 11, 12]⟩,⟨model36,[9, 3, 2, 4, 5, 8, 7, 0, 1, 6, 10, 11, 12]⟩,⟨model40,[9, 1, 3, 2, 4, 7, 8, 0, 5, 6, 10, 11, 12]⟩,⟨model39,[9, 3, 4, 0, 5, 7, 8, 1, 2, 6, 10, 11, 12]⟩,⟨model42,[9, 3, 5, 2, 6, 8, 1, 0, 4, 7, 10, 11, 12]⟩,⟨model36,[9, 3, 4, 2, 5, 8, 7, 0, 1, 6, 10, 11, 12]⟩,⟨model40,[9, 1, 2, 3, 4, 7, 8, 0, 5, 6, 10, 11, 12]⟩,⟨model37,[9, 3, 4, 0, 5, 8, 1, 6, 7, 2, 10, 11, 12]⟩,⟨model39,[9, 3, 0, 5, 4, 7, 8, 1, 2, 6, 10, 11, 12]⟩,⟨model42,[9, 3, 2, 6, 5, 8, 1, 0, 4, 7, 10, 11, 12]⟩,⟨model37,[9, 3, 0, 5, 4, 8, 1, 6, 7, 2, 10, 11, 12]⟩,⟨model39,[9, 0, 5, 3, 4, 7, 8, 1, 2, 6, 10, 11, 12]⟩,⟨model42,[9, 2, 6, 3, 5, 8, 1, 0, 4, 7, 10, 11, 12]⟩,⟨model37,[9, 0, 5, 3, 4, 8, 1, 6, 7, 2, 10, 11, 12]⟩,⟨model41,[9, 1, 5, 2, 6, 0, 4, 7, 8, 3, 10, 11, 12]⟩]
theorem done : Root [4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0] := by apply finite_root _ records <;> decide +kernel
end EFLM31FiveCases.R01
