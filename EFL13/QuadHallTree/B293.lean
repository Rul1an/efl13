module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B292
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R257 : EFLQuadHall.rootGood [9,8,4,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R257N000
def R258N000plans : List Cert := [
]
theorem R258N000 : EFLQuadHall.Node [] 13 [9,8,5,1,1,0,0,0,0,0,0,0,0] [9,8,5,1,1,0,0,0,0,0,0,0,0] [9,8,5,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R258N000plans <;> decide +kernel
theorem R258 : EFLQuadHall.rootGood [9,8,5,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R258N000
def R259N000plans : List Cert := [
]
theorem R259N000 : EFLQuadHall.Node [] 13 [9,9,2,2,1,1,0,0,0,0,0,0,0] [9,9,2,2,1,1,0,0,0,0,0,0,0] [9,9,2,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R259N000plans <;> decide +kernel
theorem R259 : EFLQuadHall.rootGood [9,9,2,2,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R259N000
def R260N000plans : List Cert := [
]
theorem R260N000 : EFLQuadHall.Node [] 13 [9,9,3,2,1,0,0,0,0,0,0,0,0] [9,9,3,2,1,0,0,0,0,0,0,0,0] [9,9,3,2,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R260N000plans <;> decide +kernel
theorem R260 : EFLQuadHall.rootGood [9,9,3,2,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R260N000
def R261N000plans : List Cert := [
]
theorem R261N000 : EFLQuadHall.Node [] 13 [9,9,3,3,0,0,0,0,0,0,0,0,0] [9,9,3,3,0,0,0,0,0,0,0,0,0] [9,9,3,3,0,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R261N000plans <;> decide +kernel
end EFLQuadHallTree
