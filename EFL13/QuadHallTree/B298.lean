module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B297
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R277 : EFLQuadHall.rootGood [10,5,3,3,2,1,0,0,0,0,0,0,0] := EFLQuadHall.root R277N000
def R278N000plans : List Cert := [
]
theorem R278N000 : EFLQuadHall.Node [] 13 [10,5,3,3,3,0,0,0,0,0,0,0,0] [10,5,3,3,3,0,0,0,0,0,0,0,0] [10,5,3,3,3,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R278N000plans <;> decide +kernel
theorem R278 : EFLQuadHall.rootGood [10,5,3,3,3,0,0,0,0,0,0,0,0] := EFLQuadHall.root R278N000
def R279N000plans : List Cert := [
]
theorem R279N000 : EFLQuadHall.Node [] 13 [10,5,4,2,1,1,1,0,0,0,0,0,0] [10,5,4,2,1,1,1,0,0,0,0,0,0] [10,5,4,2,1,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R279N000plans <;> decide +kernel
theorem R279 : EFLQuadHall.rootGood [10,5,4,2,1,1,1,0,0,0,0,0,0] := EFLQuadHall.root R279N000
def R280N000plans : List Cert := [
]
theorem R280N000 : EFLQuadHall.Node [] 13 [10,5,4,3,1,1,0,0,0,0,0,0,0] [10,5,4,3,1,1,0,0,0,0,0,0,0] [10,5,4,3,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R280N000plans <;> decide +kernel
theorem R280 : EFLQuadHall.rootGood [10,5,4,3,1,1,0,0,0,0,0,0,0] := EFLQuadHall.root R280N000
def R281N000plans : List Cert := [
]
theorem R281N000 : EFLQuadHall.Node [] 13 [10,5,5,2,1,1,0,0,0,0,0,0,0] [10,5,5,2,1,1,0,0,0,0,0,0,0] [10,5,5,2,1,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R281N000plans <;> decide +kernel
end EFLQuadHallTree
