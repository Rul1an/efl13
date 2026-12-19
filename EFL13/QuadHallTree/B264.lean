module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R143N000plans : List Cert := [
]
theorem R143N000 : EFLQuadHall.Node [] 13 [7,6,5,4,1,1,0,0,0,0,0,0,0] [7,6,5,4,1,1,0,0,0,0,0,0,0] [7,6,5,4,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R143N000plans <;> decide +kernel
theorem R143 : EFLQuadHall.rootGood [7,6,5,4,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R143N000
def R144N000plans : List Cert := [
]
theorem R144N000 : EFLQuadHall.Node [] 13 [7,6,5,5,1,0,0,0,0,0,0,0,0] [7,6,5,5,1,0,0,0,0,0,0,0,0] [7,6,5,5,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R144N000plans <;> decide +kernel
theorem R144 : EFLQuadHall.rootGood [7,6,5,5,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R144N000
def R145N000plans : List Cert := [
]
theorem R145N000 : EFLQuadHall.Node [] 13 [7,6,6,2,1,1,1,0,0,0,0,0,0] [7,6,6,2,1,1,1,0,0,0,0,0,0] [7,6,6,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R145N000plans <;> decide +kernel
theorem R145 : EFLQuadHall.rootGood [7,6,6,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R145N000
def R146N000plans : List Cert := [
]
theorem R146N000 : EFLQuadHall.Node [] 13 [7,6,6,3,1,1,0,0,0,0,0,0,0] [7,6,6,3,1,1,0,0,0,0,0,0,0] [7,6,6,3,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R146N000plans <;> decide +kernel
theorem R146 : EFLQuadHall.rootGood [7,6,6,3,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R146N000
end EFLQuadHallTree
