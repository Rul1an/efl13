module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R155N000plans : List Cert := [
]
theorem R155N000 : EFLQuadHall.Node [] 13 [7,7,5,3,2,0,0,0,0,0,0,0,0] [7,7,5,3,2,0,0,0,0,0,0,0,0] [7,7,5,3,2,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R155N000plans <;> decide +kernel
theorem R155 : EFLQuadHall.rootGood [7,7,5,3,2,0,0,0,0,0,0,0,0] := EFLQuadHall.root R155N000
def R156N000plans : List Cert := [
]
theorem R156N000 : EFLQuadHall.Node [] 13 [7,7,5,4,1,0,0,0,0,0,0,0,0] [7,7,5,4,1,0,0,0,0,0,0,0,0] [7,7,5,4,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R156N000plans <;> decide +kernel
theorem R156 : EFLQuadHall.rootGood [7,7,5,4,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R156N000
def R157N000plans : List Cert := [
]
theorem R157N000 : EFLQuadHall.Node [] 13 [7,7,5,5,0,0,0,0,0,0,0,0,0] [7,7,5,5,0,0,0,0,0,0,0,0,0] [7,7,5,5,0,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R157N000plans <;> decide +kernel
theorem R157 : EFLQuadHall.rootGood [7,7,5,5,0,0,0,0,0,0,0,0,0] := EFLQuadHall.root R157N000
def R158N000plans : List Cert := [
]
theorem R158N000 : EFLQuadHall.Node [] 13 [7,7,6,2,1,1,0,0,0,0,0,0,0] [7,7,6,2,1,1,0,0,0,0,0,0,0] [7,7,6,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R158N000plans <;> decide +kernel
theorem R158 : EFLQuadHall.rootGood [7,7,6,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R158N000
end EFLQuadHallTree
