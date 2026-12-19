module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R139N000plans : List Cert := [
]
theorem R139N000 : EFLQuadHall.Node [] 13 [7,6,4,4,1,1,1,0,0,0,0,0,0] [7,6,4,4,1,1,1,0,0,0,0,0,0] [7,6,4,4,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R139N000plans <;> decide +kernel
theorem R139 : EFLQuadHall.rootGood [7,6,4,4,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R139N000
def R140N000plans : List Cert := [
]
theorem R140N000 : EFLQuadHall.Node [] 13 [7,6,5,2,2,1,1,0,0,0,0,0,0] [7,6,5,2,2,1,1,0,0,0,0,0,0] [7,6,5,2,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R140N000plans <;> decide +kernel
theorem R140 : EFLQuadHall.rootGood [7,6,5,2,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R140N000
def R141N000plans : List Cert := [
]
theorem R141N000 : EFLQuadHall.Node [] 13 [7,6,5,3,2,1,0,0,0,0,0,0,0] [7,6,5,3,2,1,0,0,0,0,0,0,0] [7,6,5,3,2,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R141N000plans <;> decide +kernel
theorem R141 : EFLQuadHall.rootGood [7,6,5,3,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R141N000
def R142N000plans : List Cert := [
]
theorem R142N000 : EFLQuadHall.Node [] 13 [7,6,5,3,3,0,0,0,0,0,0,0,0] [7,6,5,3,3,0,0,0,0,0,0,0,0] [7,6,5,3,3,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R142N000plans <;> decide +kernel
theorem R142 : EFLQuadHall.rootGood [7,6,5,3,3,0,0,0,0,0,0,0,0] := EFLQuadHall.root R142N000
end EFLQuadHallTree
