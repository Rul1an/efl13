module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
def R047N000plans : List Cert := [
]
theorem R047N000 : EFLQuadHall.Node [] 13 [5,5,4,4,3,3,0,0,0,0,0,0,0] [5,5,4,4,3,3,0,0,0,0,0,0,0] [5,5,4,4,3,3,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R047N000plans <;> decide +kernel
theorem R047 : EFLQuadHall.rootGood [5,5,4,4,3,3,0,0,0,0,0,0,0] := EFLQuadHall.root R047N000
def R048N000plans : List Cert := [
]
theorem R048N000 : EFLQuadHall.Node [] 13 [5,5,4,4,4,1,1,0,0,0,0,0,0] [5,5,4,4,4,1,1,0,0,0,0,0,0] [5,5,4,4,4,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R048N000plans <;> decide +kernel
theorem R048 : EFLQuadHall.rootGood [5,5,4,4,4,1,1,0,0,0,0,0,0] := EFLQuadHall.root R048N000
def R049N000plans : List Cert := [
]
theorem R049N000 : EFLQuadHall.Node [] 13 [5,5,5,2,2,2,2,1,0,0,0,0,0] [5,5,5,2,2,2,2,1,0,0,0,0,0] [5,5,5,2,2,2,2,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R049N000plans <;> decide +kernel
theorem R049 : EFLQuadHall.rootGood [5,5,5,2,2,2,2,1,0,0,0,0,0] := EFLQuadHall.root R049N000
def R050N000plans : List Cert := [
]
theorem R050N000 : EFLQuadHall.Node [] 13 [5,5,5,3,2,2,2,0,0,0,0,0,0] [5,5,5,3,2,2,2,0,0,0,0,0,0] [5,5,5,3,2,2,2,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R050N000plans <;> decide +kernel
theorem R050 : EFLQuadHall.rootGood [5,5,5,3,2,2,2,0,0,0,0,0,0] := EFLQuadHall.root R050N000
end EFLQuadHallTree
