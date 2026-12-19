module
public import EFL13.QuadHall.Tree
public import EFL13.QuadHallSets.R000
public import EFL13.QuadHallTree.B275
@[expose] public section
open EFLM36Census EFLQuadHall
set_option maxHeartbeats 0
set_option maxRecDepth 32000
namespace EFLQuadHallTree
theorem R189 : EFLQuadHall.rootGood [8,6,2,2,2,1,1,1,1,0,0,0,0] := EFLQuadHall.root R189N000
def R190N000plans : List Cert := [
]
theorem R190N000 : EFLQuadHall.Node [] 13 [8,6,3,2,2,1,1,1,0,0,0,0,0] [8,6,3,2,2,1,1,1,0,0,0,0,0] [8,6,3,2,2,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R190N000plans <;> decide +kernel
theorem R190 : EFLQuadHall.rootGood [8,6,3,2,2,1,1,1,0,0,0,0,0] := EFLQuadHall.root R190N000
def R191N000plans : List Cert := [
]
theorem R191N000 : EFLQuadHall.Node [] 13 [8,6,3,3,2,1,1,0,0,0,0,0,0] [8,6,3,3,2,1,1,0,0,0,0,0,0] [8,6,3,3,2,1,1,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R191N000plans <;> decide +kernel
theorem R191 : EFLQuadHall.rootGood [8,6,3,3,2,1,1,0,0,0,0,0,0] := EFLQuadHall.root R191N000
def R192N000plans : List Cert := [
]
theorem R192N000 : EFLQuadHall.Node [] 13 [8,6,3,3,3,1,0,0,0,0,0,0,0] [8,6,3,3,3,1,0,0,0,0,0,0,0] [8,6,3,3,3,1,0,0,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R192N000plans <;> decide +kernel
theorem R192 : EFLQuadHall.rootGood [8,6,3,3,3,1,0,0,0,0,0,0,0] := EFLQuadHall.root R192N000
def R193N000plans : List Cert := [
]
theorem R193N000 : EFLQuadHall.Node [] 13 [8,6,4,2,1,1,1,1,0,0,0,0,0] [8,6,4,2,1,1,1,1,0,0,0,0,0] [8,6,4,2,1,1,1,1,0,0,0,0,0] := by
  apply leaf _ _ _ _ _ R193N000plans <;> decide +kernel
end EFLQuadHallTree
