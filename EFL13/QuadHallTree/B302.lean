module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B301
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R293 : EFLQuadHall.rootGood [10,8,2,1,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R293N000
def R294N000plans : List Cert := [
]
theorem R294N000 : EFLQuadHall.Node [] 13 [10,8,3,1,1,1,0,0,0,0,0,0,0] [10,8,3,1,1,1,0,0,0,0,0,0,0] [10,8,3,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R294N000plans <;> decide +kernel
theorem R294 : EFLQuadHall.rootGood [10,8,3,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R294N000
def R295N000plans : List Cert := [
]
theorem R295N000 : EFLQuadHall.Node [] 13 [10,9,2,1,1,1,0,0,0,0,0,0,0] [10,9,2,1,1,1,0,0,0,0,0,0,0] [10,9,2,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R295N000plans <;> decide +kernel
theorem R295 : EFLQuadHall.rootGood [10,9,2,1,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R295N000
def R296N000plans : List Cert := [
]
theorem R296N000 : EFLQuadHall.Node [] 13 [10,9,3,1,1,0,0,0,0,0,0,0,0] [10,9,3,1,1,0,0,0,0,0,0,0,0] [10,9,3,1,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R296N000plans <;> decide +kernel
theorem R296 : EFLQuadHall.rootGood [10,9,3,1,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R296N000
def R297N000plans : List Cert := [
]
theorem R297N000 : EFLQuadHall.Node [] 13 [10,10,1,1,1,1,0,0,0,0,0,0,0] [10,10,1,1,1,1,0,0,0,0,0,0,0] [10,10,1,1,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R297N000plans <;> decide +kernel
end EFLQuadHallTree
