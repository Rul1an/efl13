module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B286
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R233 : EFLQuadHall.rootGood [9,5,5,3,2,0,0,0,0,0,0,0,0] := EFLQuadHall.root R233N000
def R234N000plans : List Cert := [
]
theorem R234N000 : EFLQuadHall.Node [] 13 [9,5,5,4,1,0,0,0,0,0,0,0,0] [9,5,5,4,1,0,0,0,0,0,0,0,0] [9,5,5,4,1,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R234N000plans <;> decide +kernel
theorem R234 : EFLQuadHall.rootGood [9,5,5,4,1,0,0,0,0,0,0,0,0] := EFLQuadHall.root R234N000
def R235N000plans : List Cert := [
]
theorem R235N000 : EFLQuadHall.Node [] 13 [9,5,5,5,0,0,0,0,0,0,0,0,0] [9,5,5,5,0,0,0,0,0,0,0,0,0] [9,5,5,5,0,0,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R235N000plans <;> decide +kernel
theorem R235 : EFLQuadHall.rootGood [9,5,5,5,0,0,0,0,0,0,0,0,0] := EFLQuadHall.root R235N000
def R236N000plans : List Cert := [
]
theorem R236N000 : EFLQuadHall.Node [] 13 [9,6,2,2,2,1,1,1,0,0,0,0,0] [9,6,2,2,2,1,1,1,0,0,0,0,0] [9,6,2,2,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R236N000plans <;> decide +kernel
theorem R236 : EFLQuadHall.rootGood [9,6,2,2,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R236N000
def R237N000plans : List Cert := [
]
theorem R237N000 : EFLQuadHall.Node [] 13 [9,6,3,2,2,1,1,0,0,0,0,0,0] [9,6,3,2,2,1,1,0,0,0,0,0,0] [9,6,3,2,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R237N000plans <;> decide +kernel
end EFLQuadHallTree
