module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R111N000plans : List Cert := [
]
theorem R111N000 : EFLQuadHall.Node [] 13 [7,4,3,3,2,2,2,1,0,0,0,0,0] [7,4,3,3,2,2,2,1,0,0,0,0,0] [7,4,3,3,2,2,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R111N000plans <;> decide +kernel
theorem R111 : EFLQuadHall.rootGood [7,4,3,3,2,2,2,1,0,0,0,0,0] := EFLQuadHall.root R111N000
def R112N000plans : List Cert := [
]
theorem R112N000 : EFLQuadHall.Node [] 13 [7,4,3,3,3,2,2,0,0,0,0,0,0] [7,4,3,3,3,2,2,0,0,0,0,0,0] [7,4,3,3,3,2,2,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R112N000plans <;> decide +kernel
theorem R112 : EFLQuadHall.rootGood [7,4,3,3,3,2,2,0,0,0,0,0,0] := EFLQuadHall.root R112N000
def R113N000plans : List Cert := [
]
theorem R113N000 : EFLQuadHall.Node [] 13 [7,4,4,2,2,2,1,1,1,0,0,0,0] [7,4,4,2,2,2,1,1,1,0,0,0,0] [7,4,4,2,2,2,1,1,1,0,0,0,0] := by
  apply leaf _ _ _ _ _ R113N000plans <;> decide +kernel
theorem R113 : EFLQuadHall.rootGood [7,4,4,2,2,2,1,1,1,0,0,0,0] := EFLQuadHall.root R113N000
def R114N000plans : List Cert := [
]
theorem R114N000 : EFLQuadHall.Node [] 13 [7,4,4,3,2,2,1,1,0,0,0,0,0] [7,4,4,3,2,2,1,1,0,0,0,0,0] [7,4,4,3,2,2,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R114N000plans <;> decide +kernel
theorem R114 : EFLQuadHall.rootGood [7,4,4,3,2,2,1,1,0,0,0,0,0] := EFLQuadHall.root R114N000
end EFLQuadHallTree
